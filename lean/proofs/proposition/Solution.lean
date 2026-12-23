import Target
import Mathlib

def shannonData (n : ℕ) : ℕ :=
  ([0,1,32,2,64,3,1024,16,8,68,4,6,5,48,10,128,12,18,4096,34,40,256,512,
    130,66,42,17,9,96,33,24,14,11,258,136,520,260,8192,2048,72,138,
    131072,100,528,2080,20,514,160,36,65,104,73,19,67,21,26,168,74,162,1028,288] : List ℕ).getD n 0

def spiralCellFast (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0,0) else
    let r := (Nat.sqrt i + 1)/2
    let d : ℕ := i - (2*r-1)^2
    let R : ℤ := r
    let D : ℤ := d
    if d < 2*r then (R, 1-R+D)
    else if d < 4*r then (3*R-1-D,R)
    else if d < 6*r then (-R,5*R-1-D)
    else (D-7*R+1,-R)

def fastAttack (i j : ℕ) : Prop :=
  let (x,y) := spiralCellFast i
  let (u,v) := spiralCellFast j
  ((x-u).natAbs,(y-v).natAbs) = (1,2) ∨
    ((x-u).natAbs,(y-v).natAbs) = (2,1)

instance (i j : ℕ) : Decidable (fastAttack i j) := by
  unfold fastAttack
  infer_instance

theorem fast_cell_certificate : ∀ i : Fin 440, spiralCellFast i = shannonCell i := by
  decide +kernel

theorem fast_cell_eq {i : ℕ} (hi : i < 440) : spiralCellFast i = shannonCell i :=
  fast_cell_certificate ⟨i,hi⟩

theorem fastAttack_iff {i j : ℕ} (hi : i < 440) (hj : j < 440) :
    fastAttack i j ↔ shannonAttack i j := by
  unfold fastAttack shannonAttack
  rw [fast_cell_eq hi,fast_cell_eq hj]

def shannonTrial (n v : ℕ) : List Bool :=
  shannonPrefix shannonData n ++ shannonBits v ++ [true]

def priorUsed (n v : ℕ) : Bool :=
  (List.range n).any (fun i => shannonData i = v)

theorem priorUsed_iff {n v : ℕ} :
    priorUsed n v = true ↔ ∃ i < n, shannonData i = v := by
  simp [priorUsed, List.any_eq_true]

theorem shannon_bits_length (v : ℕ) : (shannonBits v).length = v.log2+1 := by
  simp [shannonBits]

theorem shannon_bits_first {v : ℕ} (hv : 0 < v) : (shannonBits v)[0]? = some true := by
  rw [shannonBits, List.getElem?_ofFn, dite_eq_left (by omega : 0 < v.log2+1)]
  simp [Nat.testBit_log2 (by omega : v ≠ 0)]

theorem shannon_trial_first {n v : ℕ} (hv : 0 < v) :
    (shannonTrial n v)[(shannonPrefix shannonData n).length]? = some true := by
  unfold shannonTrial
  rw [List.getElem?_append, List.length_append, ite_eq_left (by rw [shannon_bits_length]; omega),
    List.getElem?_append, ite_eq_right (by omega : ¬ (shannonPrefix shannonData n).length <
      (shannonPrefix shannonData n).length), Nat.sub_self, shannon_bits_first hv]

theorem shannon_trial_extra (n v : ℕ) :
    (shannonTrial n v)[(shannonPrefix shannonData n).length+v.log2+1]? = some true := by
  unfold shannonTrial
  rw [List.getElem?_append, List.length_append, shannon_bits_length, Nat.add_assoc]
  simp

theorem shannon_trial_old {n v i : ℕ} (hi : (shannonPrefix shannonData n)[i]? = some true) :
    (shannonTrial n v)[i]? = some true := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).choose
  unfold shannonTrial
  rw [List.getElem?_append, List.length_append, ite_eq_left (by omega),
      List.getElem?_append, ite_eq_left hlt, hi]

-- The bits of all 61 terms, followed by the required next leading one.
def wordCode : ℕ :=
  5511891230742006414599115850008696503698435495994062872440588159452729618005920060662883897857108992881114020398437428651492614

def wordBit (i : ℕ) : Bool := wordCode.testBit i

def prefixLen (n : ℕ) : ℕ :=
  ([0,1,2,8,10,17,19,30,35,39,46,49,52,55,61,65,73,77,82,95,101,107,116,126,134,141,147,152,156,163,169,174,178,182,191,199,209,218,232,244,251,259,277,284,294,306,311,321,329,335,342,349,356,361,368,373,378,386,393,401,412,421] : List ℕ).getD n 0

theorem prefix_certificate :
    ∀ n : Fin 62, shannonPrefix shannonData n =
      (List.range (prefixLen n)).map wordBit := by
  decide +kernel

theorem prefix_eq {n : ℕ} (hn : n ≤ 61) :
    shannonPrefix shannonData n = (List.range (prefixLen n)).map wordBit :=
  prefix_certificate ⟨n,by omega⟩

theorem prefix_length {n : ℕ} (hn : n ≤ 61) :
    (shannonPrefix shannonData n).length = prefixLen n := by
  rw [prefix_eq hn]
  simp

theorem prefix_get {n i : ℕ} (hn : n ≤ 61) (hi : i < prefixLen n) :
    (shannonPrefix shannonData n)[i]? = some (wordBit i) := by
  rw [prefix_eq hn]
  simp [hi]

def trialBit (n v i : ℕ) : Bool :=
  if i < prefixLen n then wordBit i
  else if i < prefixLen n+v.log2+1 then v.testBit (v.log2-(i-prefixLen n))
  else decide (i = prefixLen n+v.log2+1)

theorem trialBit_iff {n v i : ℕ} (hn : n ≤ 61) :
    trialBit n v i = true ↔ (shannonTrial n v)[i]? = some true := by
  unfold trialBit shannonTrial
  rw [List.getElem?_append, List.length_append, prefix_length hn, shannon_bits_length]
  by_cases h : i < prefixLen n
  · rw [ite_eq_left h, ite_eq_left (by omega), List.getElem?_append, prefix_length hn,
      ite_eq_left h, prefix_get hn h]
    simp
  · rw [ite_eq_right h]
    by_cases h2 : i < prefixLen n+v.log2+1
    · rw [ite_eq_left h2, ite_eq_left (by omega), List.getElem?_append, prefix_length hn,
        ite_eq_right h, shannonBits, List.getElem?_ofFn, dite_eq_left (by omega)]
      simp
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
      simp only [decide_eq_true_eq]
      by_cases he : i = prefixLen n+v.log2+1
      · simp [he, Nat.add_assoc]
      · have hpos : 0 < i - (prefixLen n + (v.log2+1)) := by omega
        rw [List.getElem?_eq_none (by simp; omega)]
        simp [he]

theorem prefix_succ (n : ℕ) :
    shannonPrefix shannonData (n+1) = shannonPrefix shannonData n ++ shannonBits (shannonData n) := by
  simp [shannonPrefix, List.range_succ]

theorem chosen_extra_certificate :
    ∀ n : Fin 61, 0 < n.val → wordBit (prefixLen (n.val+1)) = true := by
  decide +kernel

theorem chosen_length_certificate :
    ∀ n : Fin 61, 0 < n.val →
      prefixLen (n.val+1) = prefixLen n.val+(shannonData n.val).log2+1 ∧
      prefixLen (n.val+1) < 440 := by
  decide +kernel

theorem chosen_live {n i : ℕ} (hn : 0 < n) (hn' : n ≤ 60)
    (hi : (shannonTrial n (shannonData n))[i]? = some true) :
    i < 440 ∧ wordBit i = true := by
  obtain ⟨hlen,hbound⟩ := chosen_length_certificate ⟨n,by omega⟩ hn
  change prefixLen (n+1) < 440 at hbound
  unfold shannonTrial at hi
  rw [← prefix_succ, List.getElem?_append, prefix_length (by omega : n+1≤61)] at hi
  split_ifs at hi with h
  · rw [prefix_get (by omega : n+1≤61) h] at hi
    exact ⟨by omega, Option.some.inj hi⟩
  · have he : i = prefixLen (n+1) := by
      have := (List.getElem?_eq_some_iff.mp hi).choose
      simp at this
      omega
    rw [he]
    exact ⟨hbound,chosen_extra_certificate ⟨n,by omega⟩ hn⟩

-- A finite occupancy bitmap certifies that every knight neighbour of a one is clear.
def occupancyCode : ℕ := 20733235789447190286177960905170909345856489935659028622910198417670726453123442021663582007576135592722680677611610229496992244844776971927644711604633404172108999612694528

def occupied (x y : ℤ) : Bool :=
  if -12 ≤ x ∧ x ≤ 12 ∧ -12 ≤ y ∧ y ≤ 12 then
    occupancyCode.testBit (25*(x+12).toNat+(y+12).toNat)
  else false

def localSafety (i : ℕ) : Prop :=
  let (x,y) := spiralCellFast i
  occupied x y = true ∧
  occupied (x+1) (y+2) = false ∧ occupied (x+1) (y-2) = false ∧
  occupied (x-1) (y+2) = false ∧ occupied (x-1) (y-2) = false ∧
  occupied (x+2) (y+1) = false ∧ occupied (x+2) (y-1) = false ∧
  occupied (x-2) (y+1) = false ∧ occupied (x-2) (y-1) = false

instance (i : ℕ) : Decidable (localSafety i) := by
  unfold localSafety
  infer_instance

theorem wordSafety_certificate :
    ∀ i : Fin 440, wordBit i = true → localSafety i := by
  decide +kernel

theorem word_safe {i j : ℕ} (hi : i < 440) (hj : j < 440)
    (hwi : wordBit i = true) (hwj : wordBit j = true) : ¬ shannonAttack i j := by
  intro ha
  have hf := (fastAttack_iff hi hj).2 ha
  have hs := wordSafety_certificate ⟨i,hi⟩ hwi
  have ht := wordSafety_certificate ⟨j,hj⟩ hwj
  change localSafety i at hs
  change localSafety j at ht
  unfold localSafety at hs ht
  unfold fastAttack at hf
  generalize spiralCellFast i = u at hs hf
  generalize spiralCellFast j = v at ht hf
  obtain ⟨x,y⟩ := u
  obtain ⟨p,q⟩ := v
  simp only [Prod.mk.injEq] at hf
  obtain ⟨_,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hs
  have ht' : occupied p q = true := ht.1
  rcases hf with ⟨hx,hy⟩|⟨hx,hy⟩
  all_goals
    rcases Int.natAbs_eq_iff.mp hx with hxx|hxx <;>
      rcases Int.natAbs_eq_iff.mp hy with hyy|hyy
  all_goals
    norm_num at hxx hyy
  all_goals
    have hx' : p = x+1 ∨ p = x-1 ∨ p = x+2 ∨ p = x-2 := by omega
    have hy' : q = y+1 ∨ q = y-1 ∨ q = y+2 ∨ q = y-2 := by omega
    rcases hx' with rfl|rfl|rfl|rfl <;> rcases hy' with rfl|rfl|rfl|rfl <;> try omega
    all_goals simp_all

theorem chosen_allowed {n : ℕ} (hn : 0 < n) (hn' : n ≤ 60)
    (hp : 0 < shannonData n) (hu : priorUsed n (shannonData n) = false) :
    shannonAllowed shannonData n (shannonData n) := by
  refine ⟨hp,?_,?_⟩
  · intro i hi he
    have ht := priorUsed_iff.mpr ⟨i,hi,he⟩
    rw [hu] at ht
    contradiction
  · intro i j hi hj
    obtain ⟨hil,hit⟩ := chosen_live hn hn' hi
    obtain ⟨hjl,hjt⟩ := chosen_live hn hn' hj
    exact word_safe hil hjl hit hjt

-- For each possible shorter bit length, a blocked mandatory one excludes the whole range.
-- Any remaining smaller integer has either an earlier occurrence or a pair of attacking ones.
inductive RejectionWitness where
  | used (i : ℕ)
  | attack (i j : ℕ)

def blockedTable : List (List (Option ℕ)) :=
  [
    [],
    [none],
    [none, some 1, some 2, some 1, some 2, none],
    [some 2, none],
    [some 8, some 1, some 10, some 1, some 2, none, none],
    [none, none],
    [none, some 8, some 1, some 10, some 1, some 8, some 1,
      some 2, some 1, some 2, none],
    [some 2, none, some 2, some 17, none],
    [some 17, some 18, some 19, none],
    [some 17, some 18, some 19, none, some 19, some 8, none],
    [some 8, none, none],
    [none, some 10, none],
    [some 10, none, none],
    [none, some 54, some 55, some 30, some 35, none],
    [none, none, some 35, none],
    [some 17, some 18, some 17, some 18, some 19, none, some 43,
      none],
    [none, some 46, some 43, none],
    [some 49, some 46, none, some 50, none],
    [some 52, some 49, some 50, some 55, some 30, none, some 30,
      some 55, some 30, some 55, some 30, some 61, none],
    [some 35, none, some 35, none, some 63, none],
    [some 63, none, some 39, none, some 39, none],
    [some 73, none, some 73, some 74, some 43, none, some 43,
      some 46, none],
    [some 46, some 49, some 82, some 49, some 80, some 49, some 50,
      some 49, some 50, none],
    [some 52, some 55, some 54, some 55, some 56, none, some 56,
      none],
    [some 56, some 95, none, some 61, none, some 61, none],
    [some 63, none, some 99, none, some 65, none],
    [some 65, none, some 103, none, none],
    [none, some 107, none, none],
    [none, some 73, some 74, some 73, some 74, some 77, none],
    [some 77, some 80, none, some 80, none, none],
    [none, some 82, none, some 82, none],
    [none, none, some 126, none],
    [some 132, none, none, none],
    [some 134, some 181, some 132, none, some 134, some 95, none,
      some 95, none],
    [some 99, none, some 99, none, some 143, none, some 101,
      none],
    [some 101, none, some 103, some 152, some 107, none, some 107,
      some 152, some 157, none],
    [some 155, none, some 155, some 156, some 157, none, some 163,
      some 116, none],
    [some 116, some 163, some 168, some 169, some 170, none, some 168,
      none, some 168, some 169, some 170, some 175, some 126, none],
    [some 126, some 175, some 176, some 181, some 132, none, some 132,
      some 181, some 132, some 181, some 132, none],
    [some 134, some 189, none, some 139, none, some 139, none],
    [some 141, none, some 143, none, some 195, none, some 145,
      none],
    [some 145, none, some 147, none, some 151, some 152, some 151,
      some 152, some 155, some 156, some 155, some 156, some 209, some 156,
      some 157, some 156, some 157, none],
    [none, some 218, some 163, none, some 163, some 218, none],
    [some 168, some 169, some 168, some 169, none, some 169, some 170,
      some 169, some 170, none],
    [some 174, some 175, some 174, some 175, some 176, none, some 178,
      some 181, some 180, some 181, some 182, none],
    [some 182, none, some 182, none, none],
    [some 247, some 244, some 189, none, some 189, none, some 191,
      none, some 195, none],
    [some 195, none, some 255, none, some 255, none, some 199,
      none],
    [some 199, none, none, none, some 205, none],
    [some 205, none, some 209, none, some 209, none, none],
    [none, some 341, none, some 277, some 278, some 215, none],
    [some 215, some 218, none, some 218, some 281, none, none],
    [some 284, some 289, none, none, none],
    [some 359, some 360, some 289, some 294, none, none, none],
    [some 232, none, some 232, none, none],
    [none, some 300, none, some 306, none],
    [none, none, some 308, none, some 306, some 311, some 244,
      none],
    [some 244, some 247, none, some 247, none, some 251, none],
    [some 251, none, some 255, none, some 255, none, some 323,
      none],
    [some 257, none, some 257, none, some 259, some 332, some 329,
      none, some 335, some 332, none],
    [none, some 335, none, some 341, some 342, some 343, none,
      some 341, none]
  ]

def rejectionTable : List (List (ℕ × RejectionWitness)) :=
  [
    [],
    [],
    [(1, .used 1)],
    [],
    [(32, .used 2), (33, .attack 15 2), (34, .attack 14 1), (35, .attack 14 1), (36, .attack 10 13), (37, .attack 10 13), (38, .attack 10 13),
      (39, .attack 10 13), (40, .attack 12 1), (41, .attack 12 1), (42, .attack 12 1), (43, .attack 12 1), (44, .attack 10 13), (45, .attack 10 13),
      (46, .attack 10 13), (47, .attack 10 13), (48, .attack 11 8), (49, .attack 11 8), (50, .attack 11 8), (51, .attack 11 8), (52, .attack 10 13),
      (53, .attack 10 13), (54, .attack 10 13), (55, .attack 10 13), (56, .attack 11 8), (57, .attack 11 8), (58, .attack 11 8), (59, .attack 11 8),
      (60, .attack 10 13), (61, .attack 10 13), (62, .attack 10 13), (63, .attack 10 13)],
    [(1, .used 1), (2, .used 3)],
    [(1, .used 1)],
    [(2, .used 3), (3, .used 5)],
    [],
    [(8, .used 8), (9, .attack 42 19), (10, .attack 41 18), (11, .attack 41 18), (12, .attack 40 17), (13, .attack 40 17), (14, .attack 40 17),
      (15, .attack 40 17), (64, .used 4), (65, .attack 45 8), (66, .attack 44 19), (67, .attack 44 19)],
    [(2, .used 3), (3, .used 5)],
    [(1, .used 1), (4, .used 10), (5, .attack 51 10)],
    [(2, .used 3), (3, .used 5), (4, .used 10)],
    [(1, .used 1), (32, .used 2), (33, .attack 60 35), (34, .attack 59 30), (35, .attack 59 30), (36, .attack 55 58), (37, .attack 55 58),
      (38, .attack 55 58), (39, .attack 55 58), (40, .attack 57 54), (41, .attack 57 54), (42, .attack 57 54), (43, .attack 57 54), (44, .attack 55 58),
      (45, .attack 55 58), (46, .attack 55 58), (47, .attack 55 58)],
    [(1, .used 1), (2, .used 3), (3, .used 5), (8, .used 8), (9, .attack 64 35)],
    [(32, .used 2), (33, .attack 70 19), (34, .attack 69 18), (35, .attack 69 18), (36, .attack 68 17), (37, .attack 68 17), (38, .attack 68 17),
      (39, .attack 68 17), (40, .attack 67 18), (41, .attack 67 18), (42, .attack 67 18), (43, .attack 67 18), (44, .attack 67 18), (45, .attack 67 18),
      (46, .attack 67 18), (47, .attack 67 18), (48, .used 13), (49, .attack 66 17), (50, .attack 66 17), (51, .attack 66 17), (52, .attack 66 17),
      (53, .attack 66 17), (54, .attack 66 17), (55, .attack 66 17), (56, .attack 66 17), (57, .attack 66 17), (58, .attack 66 17), (59, .attack 66 17),
      (60, .attack 66 17), (61, .attack 66 17), (62, .attack 66 17), (63, .attack 66 17)],
    [(1, .used 1), (8, .used 8), (9, .attack 76 43), (10, .used 14), (11, .attack 75 46)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 78 49), (16, .used 7), (17, .attack 81 50)],
    [(32, .used 2), (33, .attack 87 30), (34, .attack 86 55), (35, .attack 86 55), (36, .attack 85 50), (37, .attack 85 50), (38, .attack 85 50),
      (39, .attack 85 50), (40, .attack 84 49), (41, .attack 84 49), (42, .attack 84 49), (43, .attack 84 49), (44, .attack 84 49), (45, .attack 84 49),
      (46, .attack 84 49), (47, .attack 84 49), (48, .used 13), (49, .attack 83 52), (50, .attack 83 52), (51, .attack 83 52), (52, .attack 83 52),
      (53, .attack 83 52), (54, .attack 83 52), (55, .attack 83 52), (56, .attack 83 52), (57, .attack 83 52), (58, .attack 83 52), (59, .attack 83 52),
      (60, .attack 83 52), (61, .attack 83 52), (62, .attack 83 52), (63, .attack 83 52)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .attack 98 35), (10, .used 14), (11, .attack 98 35), (12, .used 16),
      (13, .attack 96 35), (14, .attack 96 35), (15, .attack 96 35), (32, .used 2), (33, .attack 100 63)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .attack 104 39), (10, .used 14), (11, .attack 104 39), (12, .used 16),
      (13, .attack 102 63), (14, .attack 102 63), (15, .attack 102 63), (32, .used 2), (33, .attack 106 39), (34, .used 19), (35, .attack 106 39),
      (36, .attack 104 39), (37, .attack 104 39), (38, .attack 104 39), (39, .attack 104 39)],
    [(2, .used 3), (3, .used 5), (32, .used 2), (33, .attack 112 43), (34, .used 19), (35, .attack 111 74), (36, .attack 110 73),
      (37, .attack 110 73), (38, .attack 110 73), (39, .attack 110 73), (40, .used 20), (41, .attack 109 112), (42, .attack 111 74), (43, .attack 109 112),
      (44, .attack 110 73), (45, .attack 109 112), (46, .attack 110 73), (47, .attack 109 112), (48, .used 13), (49, .attack 108 73), (50, .attack 108 73),
      (51, .attack 108 73), (52, .attack 108 73), (53, .attack 108 73), (54, .attack 108 73), (55, .attack 108 73), (56, .attack 108 73), (57, .attack 108 73),
      (58, .attack 108 73), (59, .attack 108 73), (60, .attack 108 73), (61, .attack 108 73), (62, .attack 108 73), (63, .attack 108 73)],
    [],
    [(32, .used 2), (33, .attack 131 56), (34, .used 19), (35, .attack 130 55), (36, .attack 129 54), (37, .attack 129 54), (38, .attack 129 54),
      (39, .attack 129 54), (40, .used 20), (41, .attack 128 55), (42, .attack 128 55), (43, .attack 128 55), (44, .attack 128 55), (45, .attack 128 55),
      (46, .attack 128 55), (47, .attack 128 55), (48, .used 13), (49, .attack 127 52), (50, .attack 127 52), (51, .attack 127 52), (52, .attack 127 52),
      (53, .attack 127 52), (54, .attack 127 52), (55, .attack 127 52), (56, .attack 127 52), (57, .attack 127 52), (58, .attack 127 52), (59, .attack 127 52),
      (60, .attack 127 52), (61, .attack 127 52), (62, .attack 127 52), (63, .attack 127 52), (128, .used 15), (129, .attack 133 56)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 135 56), (16, .used 7), (17, .attack 138 61), (18, .used 17),
      (19, .attack 138 61), (20, .attack 136 95), (21, .attack 136 95), (22, .attack 136 95), (23, .attack 136 95), (24, .attack 135 56), (25, .attack 135 56),
      (26, .attack 135 56), (27, .attack 135 56), (28, .attack 135 56), (29, .attack 135 56), (30, .attack 135 56), (31, .attack 135 56), (64, .used 4),
      (65, .attack 140 61)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .attack 144 99), (10, .used 14), (11, .attack 144 99), (12, .used 16),
      (13, .attack 142 63), (14, .attack 142 63), (15, .attack 142 63), (32, .used 2), (33, .attack 146 65), (34, .used 19), (35, .attack 146 65),
      (36, .attack 144 99), (37, .attack 144 99), (38, .attack 144 99), (39, .attack 144 99), (40, .used 20), (41, .attack 143 146)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .attack 150 103), (10, .used 14), (11, .attack 150 103), (12, .used 16),
      (13, .attack 148 65), (14, .attack 148 65), (15, .attack 148 65), (16, .used 7)],
    [(1, .used 1), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 154 107), (8, .used 8)],
    [(1, .used 1), (64, .used 4), (65, .attack 162 77), (66, .used 24), (67, .attack 161 74), (68, .used 9), (69, .attack 160 73),
      (70, .attack 160 73), (71, .attack 160 73), (72, .attack 159 74), (73, .attack 159 74), (74, .attack 159 74), (75, .attack 159 74), (76, .attack 159 74),
      (77, .attack 159 74), (78, .attack 159 74), (79, .attack 159 74), (80, .attack 158 73), (81, .attack 158 73), (82, .attack 158 73), (83, .attack 158 73),
      (84, .attack 158 73), (85, .attack 158 73), (86, .attack 158 73), (87, .attack 158 73), (88, .attack 158 73), (89, .attack 158 73), (90, .attack 158 73),
      (91, .attack 158 73), (92, .attack 158 73), (93, .attack 158 73), (94, .attack 158 73), (95, .attack 158 73)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 164 77), (16, .used 7), (17, .used 26), (18, .used 17),
      (19, .attack 167 80), (20, .attack 165 80), (21, .attack 165 80), (22, .attack 165 80), (23, .attack 165 80), (24, .attack 164 77), (25, .attack 164 77),
      (26, .attack 164 77), (27, .attack 164 77), (28, .attack 164 77), (29, .attack 164 77), (30, .attack 164 77), (31, .attack 164 77), (32, .used 2)],
    [(1, .used 1), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 171 82), (16, .used 7), (17, .used 26),
      (18, .used 17), (19, .attack 173 82), (20, .attack 171 82), (21, .attack 171 82), (22, .attack 171 82), (23, .attack 171 82)],
    [(1, .used 1), (2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .attack 177 126),
      (12, .used 16), (13, .attack 177 126)],
    [(2, .used 3), (3, .used 5), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 179 132), (8, .used 8),
      (9, .used 27), (10, .used 14)],
    [(8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16), (13, .attack 183 134), (14, .used 31),
      (15, .attack 183 134), (64, .used 4), (65, .attack 188 95), (66, .used 24), (67, .attack 187 134), (68, .used 9), (69, .attack 188 95),
      (70, .attack 187 134), (71, .attack 187 134), (72, .attack 185 132), (73, .attack 185 132), (74, .attack 185 132), (75, .attack 185 132), (76, .attack 185 132),
      (77, .attack 185 132), (78, .attack 185 132), (79, .attack 185 132), (80, .attack 184 181), (81, .attack 184 181), (82, .attack 184 181), (83, .attack 184 181),
      (84, .attack 184 181), (85, .attack 184 181), (86, .attack 184 181), (87, .attack 184 181), (88, .attack 184 181), (89, .attack 184 181), (90, .attack 184 181),
      (91, .attack 184 181), (92, .attack 184 181), (93, .attack 184 181), (94, .attack 184 181), (95, .attack 184 181), (96, .used 28), (97, .attack 183 134),
      (98, .attack 183 134), (99, .attack 183 134), (100, .attack 183 134), (101, .attack 183 134), (102, .attack 183 134), (103, .attack 183 134), (104, .attack 183 134),
      (105, .attack 183 134), (106, .attack 183 134), (107, .attack 183 134), (108, .attack 183 134), (109, .attack 183 134), (110, .attack 183 134), (111, .attack 183 134),
      (112, .attack 183 134), (113, .attack 183 134), (114, .attack 183 134), (115, .attack 183 134), (116, .attack 183 134), (117, .attack 183 134), (118, .attack 183 134),
      (119, .attack 183 134), (120, .attack 183 134), (121, .attack 183 134), (122, .attack 183 134), (123, .attack 183 134), (124, .attack 183 134), (125, .attack 183 134),
      (126, .attack 183 134), (127, .attack 183 134), (256, .used 21), (257, .attack 190 95)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 192 99), (14, .used 31), (15, .attack 192 99), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 196 143),
      (36, .attack 194 99), (37, .attack 194 99), (38, .attack 194 99), (39, .attack 194 99), (40, .used 20), (41, .attack 196 143), (42, .used 25),
      (43, .attack 196 143), (44, .attack 194 99), (45, .attack 194 99), (46, .attack 194 99), (47, .attack 194 99), (48, .used 13), (49, .attack 192 99),
      (50, .attack 192 99), (51, .attack 192 99), (52, .attack 192 99), (53, .attack 192 99), (54, .attack 192 99), (55, .attack 192 99), (56, .attack 192 99),
      (57, .attack 192 99), (58, .attack 192 99), (59, .attack 192 99), (60, .attack 192 99), (61, .attack 192 99), (62, .attack 192 99), (63, .attack 192 99),
      (128, .used 15), (129, .attack 198 101), (130, .used 23), (131, .attack 198 101), (132, .attack 196 143), (133, .attack 196 143), (134, .attack 196 143),
      (135, .attack 196 143)],
    [(2, .used 3), (3, .used 5), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 203 152), (36, .attack 202 103),
      (37, .attack 202 103), (38, .attack 202 103), (39, .attack 202 103), (40, .used 20), (41, .attack 204 107), (42, .used 25), (43, .attack 203 152),
      (44, .attack 202 103), (45, .attack 202 103), (46, .attack 202 103), (47, .attack 202 103), (48, .used 13), (49, .attack 200 101), (50, .attack 200 101),
      (51, .attack 200 101), (52, .attack 200 101), (53, .attack 200 101), (54, .attack 200 101), (55, .attack 200 101), (56, .attack 200 101), (57, .attack 200 101),
      (58, .attack 200 101), (59, .attack 200 101), (60, .attack 200 101), (61, .attack 200 101), (62, .attack 200 101), (63, .attack 200 101), (512, .used 22),
      (513, .attack 208 157), (514, .attack 207 152), (515, .attack 207 152), (516, .attack 206 107), (517, .attack 206 107), (518, .attack 206 107), (519, .attack 206 107)],
    [(2, .used 3), (3, .used 5), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 213 156), (36, .attack 209 212),
      (37, .attack 209 212), (38, .attack 209 212), (39, .attack 209 212), (40, .used 20), (41, .attack 214 157), (42, .used 25), (43, .attack 213 156),
      (44, .attack 209 212), (45, .attack 209 212), (46, .attack 209 212), (47, .attack 209 212), (48, .used 13), (49, .attack 210 155), (50, .attack 210 155),
      (51, .attack 210 155), (52, .attack 209 212), (53, .attack 209 212), (54, .attack 209 212), (55, .attack 209 212), (56, .attack 210 155), (57, .attack 210 155),
      (58, .attack 210 155), (59, .attack 210 155), (60, .attack 209 212), (61, .attack 209 212), (62, .attack 209 212), (63, .attack 209 212), (256, .used 21),
      (257, .attack 217 116), (258, .used 33), (259, .attack 216 163)],
    [(32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 222 169), (36, .attack 221 168), (37, .attack 221 168), (38, .attack 221 168),
      (39, .attack 221 168), (40, .used 20), (41, .attack 220 163), (42, .used 25), (43, .attack 220 163), (44, .attack 220 163), (45, .attack 220 163),
      (46, .attack 220 163), (47, .attack 220 163), (48, .used 13), (49, .attack 219 116), (50, .attack 219 116), (51, .attack 219 116), (52, .attack 219 116),
      (53, .attack 219 116), (54, .attack 219 116), (55, .attack 219 116), (56, .attack 219 116), (57, .attack 219 116), (58, .attack 219 116), (59, .attack 219 116),
      (60, .attack 219 116), (61, .attack 219 116), (62, .attack 219 116), (63, .attack 219 116), (128, .used 15), (129, .attack 225 168), (130, .used 23),
      (131, .attack 225 168), (132, .attack 223 170), (133, .attack 223 170), (134, .attack 223 170), (135, .attack 223 170), (136, .used 34), (137, .attack 222 169),
      (138, .attack 222 169), (139, .attack 222 169), (140, .attack 222 169), (141, .attack 222 169), (142, .attack 222 169), (143, .attack 222 169), (144, .attack 221 168),
      (145, .attack 221 168), (146, .attack 221 168), (147, .attack 221 168), (148, .attack 221 168), (149, .attack 221 168), (150, .attack 221 168), (151, .attack 221 168),
      (152, .attack 221 168), (153, .attack 221 168), (154, .attack 221 168), (155, .attack 221 168), (156, .attack 221 168), (157, .attack 221 168), (158, .attack 221 168),
      (159, .attack 221 168), (160, .attack 220 163), (161, .attack 220 163), (162, .attack 220 163), (163, .attack 220 163), (164, .attack 220 163), (165, .attack 220 163),
      (166, .attack 220 163), (167, .attack 220 163), (168, .attack 220 163), (169, .attack 220 163), (170, .attack 220 163), (171, .attack 220 163), (172, .attack 220 163),
      (173, .attack 220 163), (174, .attack 220 163), (175, .attack 220 163), (176, .attack 220 163), (177, .attack 220 163), (178, .attack 220 163), (179, .attack 220 163),
      (180, .attack 220 163), (181, .attack 220 163), (182, .attack 220 163), (183, .attack 220 163), (184, .attack 220 163), (185, .attack 220 163), (186, .attack 220 163),
      (187, .attack 220 163), (188, .attack 220 163), (189, .attack 220 163), (190, .attack 220 163), (191, .attack 220 163), (192, .attack 219 116), (193, .attack 219 116),
      (194, .attack 219 116), (195, .attack 219 116), (196, .attack 219 116), (197, .attack 219 116), (198, .attack 219 116), (199, .attack 219 116), (200, .attack 219 116),
      (201, .attack 219 116), (202, .attack 219 116), (203, .attack 219 116), (204, .attack 219 116), (205, .attack 219 116), (206, .attack 219 116), (207, .attack 219 116),
      (208, .attack 219 116), (209, .attack 219 116), (210, .attack 219 116), (211, .attack 219 116), (212, .attack 219 116), (213, .attack 219 116), (214, .attack 219 116),
      (215, .attack 219 116), (216, .attack 219 116), (217, .attack 219 116), (218, .attack 219 116), (219, .attack 219 116), (220, .attack 219 116), (221, .attack 219 116),
      (222, .attack 219 116), (223, .attack 219 116), (224, .attack 219 116), (225, .attack 219 116), (226, .attack 219 116), (227, .attack 219 116), (228, .attack 219 116),
      (229, .attack 219 116), (230, .attack 219 116), (231, .attack 219 116), (232, .attack 219 116), (233, .attack 219 116), (234, .attack 219 116), (235, .attack 219 116),
      (236, .attack 219 116), (237, .attack 219 116), (238, .attack 219 116), (239, .attack 219 116), (240, .attack 219 116), (241, .attack 219 116), (242, .attack 219 116),
      (243, .attack 219 116), (244, .attack 219 116), (245, .attack 219 116), (246, .attack 219 116), (247, .attack 219 116), (248, .attack 219 116), (249, .attack 219 116),
      (250, .attack 219 116), (251, .attack 219 116), (252, .attack 219 116), (253, .attack 219 116), (254, .attack 219 116), (255, .attack 219 116)],
    [(32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 236 181), (36, .attack 235 176), (37, .attack 235 176), (38, .attack 235 176),
      (39, .attack 235 176), (40, .used 20), (41, .attack 234 175), (42, .used 25), (43, .attack 234 175), (44, .attack 234 175), (45, .attack 234 175),
      (46, .attack 234 175), (47, .attack 234 175), (48, .used 13), (49, .attack 233 126), (50, .attack 233 126), (51, .attack 233 126), (52, .attack 233 126),
      (53, .attack 233 126), (54, .attack 233 126), (55, .attack 233 126), (56, .attack 233 126), (57, .attack 233 126), (58, .attack 233 126), (59, .attack 233 126),
      (60, .attack 233 126), (61, .attack 233 126), (62, .attack 233 126), (63, .attack 233 126)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 245 134), (16, .used 7), (17, .used 26), (18, .used 17),
      (19, .attack 248 139), (20, .attack 246 189), (21, .attack 246 189), (22, .attack 246 189), (23, .attack 246 189), (24, .used 30), (25, .attack 245 134),
      (26, .attack 245 134), (27, .attack 245 134), (28, .attack 245 134), (29, .attack 245 134), (30, .attack 245 134), (31, .attack 245 134), (64, .used 4),
      (65, .attack 250 139), (66, .used 24), (67, .attack 250 139), (68, .used 9), (69, .attack 248 139), (70, .attack 248 139), (71, .attack 248 139)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 252 141), (14, .used 31), (15, .attack 252 141), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 256 195),
      (36, .attack 254 143), (37, .attack 254 143), (38, .attack 254 143), (39, .attack 254 143), (40, .used 20), (41, .attack 256 195), (42, .used 25),
      (43, .attack 256 195), (44, .attack 254 143), (45, .attack 254 143), (46, .attack 254 143), (47, .attack 254 143), (48, .used 13), (49, .attack 252 141),
      (50, .attack 252 141), (51, .attack 252 141), (52, .attack 252 141), (53, .attack 252 141), (54, .attack 252 141), (55, .attack 252 141), (56, .attack 252 141),
      (57, .attack 252 141), (58, .attack 252 141), (59, .attack 252 141), (60, .attack 252 141), (61, .attack 252 141), (62, .attack 252 141), (63, .attack 252 141),
      (128, .used 15), (129, .attack 258 145), (130, .used 23), (131, .attack 258 145), (132, .attack 256 195), (133, .attack 256 195), (134, .attack 256 195),
      (135, .attack 256 195), (136, .used 34), (137, .attack 255 258)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 260 145), (14, .used 31), (15, .attack 260 145)],
    [(1, .used 1), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16), (13, .attack 280 163),
      (14, .used 31), (15, .attack 279 218), (64, .used 4), (65, .attack 283 218), (66, .used 24), (67, .attack 282 163), (68, .used 9),
      (69, .attack 283 218), (70, .attack 282 163), (71, .attack 282 163), (72, .used 39), (73, .attack 280 163), (74, .attack 280 163), (75, .attack 280 163),
      (76, .attack 280 163), (77, .attack 280 163), (78, .attack 280 163), (79, .attack 280 163), (80, .attack 279 218), (81, .attack 279 218), (82, .attack 279 218),
      (83, .attack 279 218), (84, .attack 279 218), (85, .attack 279 218), (86, .attack 279 218), (87, .attack 279 218), (88, .attack 279 218), (89, .attack 279 218),
      (90, .attack 279 218), (91, .attack 279 218), (92, .attack 279 218), (93, .attack 279 218), (94, .attack 279 218), (95, .attack 279 218), (96, .used 28),
      (97, .attack 283 218), (98, .attack 282 163), (99, .attack 282 163)],
    [(16, .used 7), (17, .used 26), (18, .used 17), (19, .attack 287 168), (20, .attack 286 169), (21, .attack 286 169), (22, .attack 286 169),
      (23, .attack 286 169), (24, .used 30), (25, .attack 285 168), (26, .attack 285 168), (27, .attack 285 168), (28, .attack 285 168), (29, .attack 285 168),
      (30, .attack 285 168), (31, .attack 285 168), (512, .used 22), (513, .attack 293 170), (514, .attack 292 169), (515, .attack 292 169), (516, .attack 291 170),
      (517, .attack 291 170), (518, .attack 291 170), (519, .attack 291 170), (520, .used 35), (521, .attack 290 169), (522, .attack 290 169), (523, .attack 290 169),
      (524, .attack 290 169), (525, .attack 290 169), (526, .attack 290 169), (527, .attack 290 169)],
    [(32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 298 175), (36, .attack 297 174), (37, .attack 297 174), (38, .attack 297 174),
      (39, .attack 297 174), (40, .used 20), (41, .attack 296 175), (42, .used 25), (43, .attack 296 175), (44, .attack 296 175), (45, .attack 296 175),
      (46, .attack 296 175), (47, .attack 296 175), (48, .used 13), (49, .attack 295 174), (50, .attack 295 174), (51, .attack 295 174), (52, .attack 295 174),
      (53, .attack 295 174), (54, .attack 295 174), (55, .attack 295 174), (56, .attack 295 174), (57, .attack 295 174), (58, .attack 295 174), (59, .attack 295 174),
      (60, .attack 295 174), (61, .attack 295 174), (62, .attack 295 174), (63, .attack 295 174), (2048, .used 38), (2049, .attack 305 182), (2050, .attack 304 181),
      (2051, .attack 304 181), (2052, .attack 303 180), (2053, .attack 303 180), (2054, .attack 303 180), (2055, .attack 303 180), (2056, .attack 302 181), (2057, .attack 302 181),
      (2058, .attack 302 181), (2059, .attack 302 181), (2060, .attack 302 181), (2061, .attack 302 181), (2062, .attack 302 181), (2063, .attack 302 181), (2064, .attack 301 178),
      (2065, .attack 301 178), (2066, .attack 301 178), (2067, .attack 301 178), (2068, .attack 301 178), (2069, .attack 301 178), (2070, .attack 301 178), (2071, .attack 301 178),
      (2072, .attack 301 178), (2073, .attack 301 178), (2074, .attack 301 178), (2075, .attack 301 178), (2076, .attack 301 178), (2077, .attack 301 178), (2078, .attack 301 178),
      (2079, .attack 301 178)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 307 182), (14, .used 31), (15, .attack 307 182), (16, .used 7), (17, .used 26), (18, .used 17), (19, .attack 309 182)],
    [(8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16), (13, .attack 312 247), (14, .used 31),
      (15, .attack 312 247), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 316 189), (36, .attack 314 189), (37, .attack 314 189),
      (38, .attack 314 189), (39, .attack 314 189), (40, .used 20), (41, .attack 313 244), (42, .used 25), (43, .attack 313 244), (44, .attack 313 244),
      (45, .attack 313 244), (46, .attack 313 244), (47, .attack 313 244), (48, .used 13), (49, .attack 312 247), (50, .attack 312 247), (51, .attack 312 247),
      (52, .attack 312 247), (53, .attack 312 247), (54, .attack 312 247), (55, .attack 312 247), (56, .attack 312 247), (57, .attack 312 247), (58, .attack 312 247),
      (59, .attack 312 247), (60, .attack 312 247), (61, .attack 312 247), (62, .attack 312 247), (63, .attack 312 247), (128, .used 15), (129, .attack 318 191),
      (130, .used 23), (131, .attack 318 191), (132, .attack 316 189), (133, .attack 316 189), (134, .attack 316 189), (135, .attack 316 189), (136, .used 34),
      (137, .attack 318 191), (138, .used 40), (139, .attack 318 191), (140, .attack 316 189), (141, .attack 316 189), (142, .attack 316 189), (143, .attack 316 189),
      (144, .attack 314 189), (145, .attack 314 189), (146, .attack 314 189), (147, .attack 314 189), (148, .attack 314 189), (149, .attack 314 189), (150, .attack 314 189),
      (151, .attack 314 189), (152, .attack 314 189), (153, .attack 314 189), (154, .attack 314 189), (155, .attack 314 189), (156, .attack 314 189), (157, .attack 314 189),
      (158, .attack 314 189), (159, .attack 314 189), (160, .attack 313 244), (161, .attack 313 244), (162, .attack 313 244), (163, .attack 313 244), (164, .attack 313 244),
      (165, .attack 313 244), (166, .attack 313 244), (167, .attack 313 244), (168, .attack 313 244), (169, .attack 313 244), (170, .attack 313 244), (171, .attack 313 244),
      (172, .attack 313 244), (173, .attack 313 244), (174, .attack 313 244), (175, .attack 313 244), (176, .attack 313 244), (177, .attack 313 244), (178, .attack 313 244),
      (179, .attack 313 244), (180, .attack 313 244), (181, .attack 313 244), (182, .attack 313 244), (183, .attack 313 244), (184, .attack 313 244), (185, .attack 313 244),
      (186, .attack 313 244), (187, .attack 313 244), (188, .attack 313 244), (189, .attack 313 244), (190, .attack 313 244), (191, .attack 313 244), (192, .attack 312 247),
      (193, .attack 312 247), (194, .attack 312 247), (195, .attack 312 247), (196, .attack 312 247), (197, .attack 312 247), (198, .attack 312 247), (199, .attack 312 247),
      (200, .attack 312 247), (201, .attack 312 247), (202, .attack 312 247), (203, .attack 312 247), (204, .attack 312 247), (205, .attack 312 247), (206, .attack 312 247),
      (207, .attack 312 247), (208, .attack 312 247), (209, .attack 312 247), (210, .attack 312 247), (211, .attack 312 247), (212, .attack 312 247), (213, .attack 312 247),
      (214, .attack 312 247), (215, .attack 312 247), (216, .attack 312 247), (217, .attack 312 247), (218, .attack 312 247), (219, .attack 312 247), (220, .attack 312 247),
      (221, .attack 312 247), (222, .attack 312 247), (223, .attack 312 247), (224, .attack 312 247), (225, .attack 312 247), (226, .attack 312 247), (227, .attack 312 247),
      (228, .attack 312 247), (229, .attack 312 247), (230, .attack 312 247), (231, .attack 312 247), (232, .attack 312 247), (233, .attack 312 247), (234, .attack 312 247),
      (235, .attack 312 247), (236, .attack 312 247), (237, .attack 312 247), (238, .attack 312 247), (239, .attack 312 247), (240, .attack 312 247), (241, .attack 312 247),
      (242, .attack 312 247), (243, .attack 312 247), (244, .attack 312 247), (245, .attack 312 247), (246, .attack 312 247), (247, .attack 312 247), (248, .attack 312 247),
      (249, .attack 312 247), (250, .attack 312 247), (251, .attack 312 247), (252, .attack 312 247), (253, .attack 312 247), (254, .attack 312 247), (255, .attack 312 247),
      (512, .used 22), (513, .attack 320 195)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 322 195), (14, .used 31), (15, .attack 322 195), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 326 255),
      (36, .attack 324 255), (37, .attack 324 255), (38, .attack 324 255), (39, .attack 324 255), (40, .used 20), (41, .attack 323 326), (42, .used 25),
      (43, .attack 323 326), (44, .attack 324 255), (45, .attack 323 326), (46, .attack 324 255), (47, .attack 323 326), (48, .used 13), (49, .attack 322 195),
      (50, .attack 322 195), (51, .attack 322 195), (52, .attack 322 195), (53, .attack 322 195), (54, .attack 322 195), (55, .attack 322 195), (56, .attack 322 195),
      (57, .attack 322 195), (58, .attack 322 195), (59, .attack 322 195), (60, .attack 322 195), (61, .attack 322 195), (62, .attack 322 195), (63, .attack 322 195),
      (128, .used 15), (129, .attack 328 199), (130, .used 23), (131, .attack 328 199), (132, .attack 326 255), (133, .attack 326 255), (134, .attack 326 255),
      (135, .attack 326 255), (136, .used 34), (137, .attack 328 199), (138, .used 40), (139, .attack 328 199), (140, .attack 326 255), (141, .attack 326 255),
      (142, .attack 326 255), (143, .attack 326 255), (144, .attack 324 255), (145, .attack 324 255), (146, .attack 324 255), (147, .attack 324 255), (148, .attack 324 255),
      (149, .attack 324 255), (150, .attack 324 255), (151, .attack 324 255), (152, .attack 324 255), (153, .attack 324 255), (154, .attack 324 255), (155, .attack 324 255),
      (156, .attack 324 255), (157, .attack 324 255), (158, .attack 324 255), (159, .attack 324 255)],
    [(2, .used 3), (3, .used 5), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 330 199), (8, .used 8),
      (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16), (13, .attack 330 199), (14, .used 31), (15, .attack 330 199),
      (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 334 205)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 336 205), (14, .used 31), (15, .attack 336 205), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 340 209),
      (36, .used 48), (37, .attack 338 209), (38, .attack 338 209), (39, .attack 338 209), (40, .used 20), (41, .attack 340 209), (42, .used 25),
      (43, .attack 340 209), (44, .attack 338 209), (45, .attack 338 209), (46, .attack 338 209), (47, .attack 338 209), (48, .used 13), (49, .attack 336 205),
      (50, .attack 336 205), (51, .attack 336 205), (52, .attack 336 205), (53, .attack 336 205), (54, .attack 336 205), (55, .attack 336 205), (56, .attack 336 205),
      (57, .attack 336 205), (58, .attack 336 205), (59, .attack 336 205), (60, .attack 336 205), (61, .attack 336 205), (62, .attack 336 205), (63, .attack 336 205),
      (64, .used 4)],
    [(1, .used 1), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 344 341), (64, .used 4), (65, .used 49),
      (66, .used 24), (67, .attack 347 278), (68, .used 9), (69, .attack 346 277), (70, .attack 346 277), (71, .attack 346 277), (72, .used 39),
      (73, .attack 348 215), (74, .attack 347 278), (75, .attack 347 278), (76, .attack 346 277), (77, .attack 346 277), (78, .attack 346 277), (79, .attack 346 277),
      (80, .attack 344 341), (81, .attack 344 341), (82, .attack 344 341), (83, .attack 344 341), (84, .attack 344 341), (85, .attack 344 341), (86, .attack 344 341),
      (87, .attack 344 341), (88, .attack 344 341), (89, .attack 344 341), (90, .attack 344 341), (91, .attack 344 341), (92, .attack 344 341), (93, .attack 344 341),
      (94, .attack 344 341), (95, .attack 344 341), (96, .used 28), (97, .attack 348 215), (98, .attack 347 278), (99, .attack 347 278), (100, .used 42),
      (101, .attack 346 277), (102, .attack 346 277), (103, .attack 346 277)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 350 215), (32, .used 2), (33, .used 29), (34, .used 19),
      (35, .attack 353 218), (36, .used 48), (37, .attack 354 281), (38, .attack 353 218), (39, .attack 353 218), (40, .used 20), (41, .attack 351 218),
      (42, .used 25), (43, .attack 351 218), (44, .attack 351 218), (45, .attack 351 218), (46, .attack 351 218), (47, .attack 351 218), (48, .used 13),
      (49, .attack 350 215), (50, .attack 350 215), (51, .attack 350 215), (52, .attack 350 215), (53, .attack 350 215), (54, .attack 350 215), (55, .attack 350 215),
      (56, .attack 350 215), (57, .attack 350 215), (58, .attack 350 215), (59, .attack 350 215), (60, .attack 350 215), (61, .attack 350 215), (62, .attack 350 215),
      (63, .attack 350 215), (64, .used 4), (65, .used 49), (66, .used 24), (67, .attack 354 281), (68, .used 9), (69, .attack 353 218),
      (70, .attack 353 218), (71, .attack 353 218), (72, .used 39)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 357 284), (8, .used 8), (9, .used 27), (10, .used 14),
      (11, .used 32), (12, .used 16), (13, .attack 357 284), (14, .used 31), (15, .attack 357 284), (16, .used 7), (17, .used 26),
      (18, .used 17)],
    [(16, .used 7), (17, .used 26), (18, .used 17), (19, .used 52), (20, .used 45), (21, .attack 363 360), (22, .attack 363 360),
      (23, .attack 363 360), (24, .used 30), (25, .attack 362 359), (26, .attack 362 359), (27, .attack 362 359), (28, .attack 362 359), (29, .attack 362 359),
      (30, .attack 362 359), (31, .attack 362 359), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 365 294), (36, .used 48),
      (37, .attack 364 289), (38, .attack 364 289), (39, .attack 364 289), (40, .used 20), (41, .attack 363 360), (42, .used 25), (43, .attack 363 360),
      (44, .attack 363 360), (45, .attack 363 360), (46, .attack 363 360), (47, .attack 363 360), (48, .used 13), (49, .attack 362 359), (50, .attack 362 359),
      (51, .attack 362 359), (52, .attack 362 359), (53, .attack 362 359), (54, .attack 362 359), (55, .attack 362 359), (56, .attack 362 359), (57, .attack 362 359),
      (58, .attack 362 359), (59, .attack 362 359), (60, .attack 362 359), (61, .attack 362 359), (62, .attack 362 359), (63, .attack 362 359), (64, .used 4),
      (65, .used 49), (66, .used 24)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 369 232), (14, .used 31), (15, .attack 369 232), (16, .used 7), (17, .used 26), (18, .used 17), (19, .used 52),
      (20, .used 45)],
    [(1, .used 1), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 375 300), (16, .used 7), (17, .used 26),
      (18, .used 17), (19, .used 52), (20, .used 45), (21, .used 54), (22, .attack 375 300), (23, .attack 375 300), (24, .used 30),
      (25, .attack 377 306)],
    [(1, .used 1), (2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32),
      (12, .used 16), (13, .attack 378 381), (14, .used 31), (15, .attack 378 381), (128, .used 15), (129, .attack 385 244), (130, .used 23),
      (131, .attack 384 311), (132, .attack 383 306), (133, .attack 383 306), (134, .attack 383 306), (135, .attack 383 306), (136, .used 34), (137, .attack 385 244),
      (138, .used 40), (139, .attack 384 311), (140, .attack 383 306), (141, .attack 383 306), (142, .attack 383 306), (143, .attack 383 306), (144, .attack 378 381),
      (145, .attack 378 381), (146, .attack 378 381), (147, .attack 378 381), (148, .attack 378 381), (149, .attack 378 381), (150, .attack 378 381), (151, .attack 378 381),
      (152, .attack 378 381), (153, .attack 378 381), (154, .attack 378 381), (155, .attack 378 381), (156, .attack 378 381), (157, .attack 378 381), (158, .attack 378 381),
      (159, .attack 378 381), (160, .used 47), (161, .attack 385 244), (162, .attack 384 311), (163, .attack 384 311), (164, .attack 383 306), (165, .attack 383 306),
      (166, .attack 383 306), (167, .attack 383 306)],
    [(4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 387 244), (16, .used 7), (17, .used 26), (18, .used 17),
      (19, .used 52), (20, .used 45), (21, .used 54), (22, .attack 388 247), (23, .attack 388 247), (24, .used 30), (25, .attack 387 244),
      (26, .used 55), (27, .attack 387 244), (28, .attack 387 244), (29, .attack 387 244), (30, .attack 387 244), (31, .attack 387 244), (64, .used 4),
      (65, .used 49), (66, .used 24), (67, .used 53), (68, .used 9), (69, .attack 390 247), (70, .attack 390 247), (71, .attack 390 247),
      (72, .used 39), (73, .used 51)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 394 251), (14, .used 31), (15, .attack 394 251), (32, .used 2), (33, .used 29), (34, .used 19), (35, .attack 398 255),
      (36, .used 48), (37, .attack 396 255), (38, .attack 396 255), (39, .attack 396 255), (40, .used 20), (41, .attack 398 255), (42, .used 25),
      (43, .attack 398 255), (44, .attack 396 255), (45, .attack 396 255), (46, .attack 396 255), (47, .attack 396 255), (48, .used 13), (49, .attack 394 251),
      (50, .attack 394 251), (51, .attack 394 251), (52, .attack 394 251), (53, .attack 394 251), (54, .attack 394 251), (55, .attack 394 251), (56, .attack 394 251),
      (57, .attack 394 251), (58, .attack 394 251), (59, .attack 394 251), (60, .attack 394 251), (61, .attack 394 251), (62, .attack 394 251), (63, .attack 394 251),
      (128, .used 15), (129, .attack 400 323), (130, .used 23), (131, .attack 400 323), (132, .attack 398 255), (133, .attack 398 255), (134, .attack 398 255),
      (135, .attack 398 255), (136, .used 34), (137, .attack 400 323), (138, .used 40), (139, .attack 400 323), (140, .attack 398 255), (141, .attack 398 255),
      (142, .attack 398 255), (143, .attack 398 255), (144, .attack 396 255), (145, .attack 396 255), (146, .attack 396 255), (147, .attack 396 255), (148, .attack 396 255),
      (149, .attack 396 255), (150, .attack 396 255), (151, .attack 396 255), (152, .attack 396 255), (153, .attack 396 255), (154, .attack 396 255), (155, .attack 396 255),
      (156, .attack 396 255), (157, .attack 396 255), (158, .attack 396 255), (159, .attack 396 255), (160, .used 47), (161, .attack 400 323)],
    [(2, .used 3), (3, .used 5), (8, .used 8), (9, .used 27), (10, .used 14), (11, .used 32), (12, .used 16),
      (13, .attack 402 257), (14, .used 31), (15, .attack 402 257), (128, .used 15), (129, .attack 408 329), (130, .used 23), (131, .attack 407 332),
      (132, .attack 406 259), (133, .attack 406 259), (134, .attack 406 259), (135, .attack 406 259), (136, .used 34), (137, .attack 408 329), (138, .used 40),
      (139, .attack 407 332), (140, .attack 406 259), (141, .attack 406 259), (142, .attack 406 259), (143, .attack 406 259), (144, .attack 404 257), (145, .attack 404 257),
      (146, .attack 404 257), (147, .attack 404 257), (148, .attack 404 257), (149, .attack 404 257), (150, .attack 404 257), (151, .attack 404 257), (152, .attack 404 257),
      (153, .attack 404 257), (154, .attack 404 257), (155, .attack 404 257), (156, .attack 404 257), (157, .attack 404 257), (158, .attack 404 257), (159, .attack 404 257),
      (160, .used 47), (161, .attack 408 329), (162, .used 58), (163, .attack 407 332), (164, .attack 406 259), (165, .attack 406 259), (166, .attack 406 259),
      (167, .attack 406 259), (168, .used 56), (169, .attack 408 329), (170, .attack 407 332), (171, .attack 407 332), (172, .attack 406 259), (173, .attack 406 259),
      (174, .attack 406 259), (175, .attack 406 259), (176, .attack 404 257), (177, .attack 404 257), (178, .attack 404 257), (179, .attack 404 257), (180, .attack 404 257),
      (181, .attack 404 257), (182, .attack 404 257), (183, .attack 404 257), (184, .attack 404 257), (185, .attack 404 257), (186, .attack 404 257), (187, .attack 404 257),
      (188, .attack 404 257), (189, .attack 404 257), (190, .attack 404 257), (191, .attack 404 257), (192, .attack 402 257), (193, .attack 402 257), (194, .attack 402 257),
      (195, .attack 402 257), (196, .attack 402 257), (197, .attack 402 257), (198, .attack 402 257), (199, .attack 402 257), (200, .attack 402 257), (201, .attack 402 257),
      (202, .attack 402 257), (203, .attack 402 257), (204, .attack 402 257), (205, .attack 402 257), (206, .attack 402 257), (207, .attack 402 257), (208, .attack 402 257),
      (209, .attack 402 257), (210, .attack 402 257), (211, .attack 402 257), (212, .attack 402 257), (213, .attack 402 257), (214, .attack 402 257), (215, .attack 402 257),
      (216, .attack 402 257), (217, .attack 402 257), (218, .attack 402 257), (219, .attack 402 257), (220, .attack 402 257), (221, .attack 402 257), (222, .attack 402 257),
      (223, .attack 402 257), (224, .attack 402 257), (225, .attack 402 257), (226, .attack 402 257), (227, .attack 402 257), (228, .attack 402 257), (229, .attack 402 257),
      (230, .attack 402 257), (231, .attack 402 257), (232, .attack 402 257), (233, .attack 402 257), (234, .attack 402 257), (235, .attack 402 257), (236, .attack 402 257),
      (237, .attack 402 257), (238, .attack 402 257), (239, .attack 402 257), (240, .attack 402 257), (241, .attack 402 257), (242, .attack 402 257), (243, .attack 402 257),
      (244, .attack 402 257), (245, .attack 402 257), (246, .attack 402 257), (247, .attack 402 257), (248, .attack 402 257), (249, .attack 402 257), (250, .attack 402 257),
      (251, .attack 402 257), (252, .attack 402 257), (253, .attack 402 257), (254, .attack 402 257), (255, .attack 402 257), (1024, .used 6), (1025, .attack 411 332),
      (1026, .attack 410 335), (1027, .attack 410 335)],
    [(1, .used 1), (4, .used 10), (5, .used 12), (6, .used 11), (7, .attack 414 335), (64, .used 4), (65, .used 49),
      (66, .used 24), (67, .used 53), (68, .used 9), (69, .attack 416 341), (70, .attack 416 341), (71, .attack 416 341), (72, .used 39),
      (73, .used 51), (74, .used 57), (75, .attack 417 342), (76, .attack 416 341), (77, .attack 416 341), (78, .attack 416 341), (79, .attack 416 341),
      (80, .attack 414 335), (81, .attack 414 335), (82, .attack 414 335), (83, .attack 414 335), (84, .attack 414 335), (85, .attack 414 335), (86, .attack 414 335),
      (87, .attack 414 335), (88, .attack 414 335), (89, .attack 414 335), (90, .attack 414 335), (91, .attack 414 335), (92, .attack 414 335), (93, .attack 414 335),
      (94, .attack 414 335), (95, .attack 414 335), (96, .used 28), (97, .attack 418 343), (98, .attack 417 342), (99, .attack 417 342), (100, .used 42),
      (101, .attack 416 341), (102, .attack 416 341), (103, .attack 416 341), (104, .used 50), (105, .attack 418 343), (106, .attack 417 342), (107, .attack 417 342),
      (108, .attack 416 341), (109, .attack 416 341), (110, .attack 416 341), (111, .attack 416 341), (112, .attack 414 335), (113, .attack 414 335), (114, .attack 414 335),
      (115, .attack 414 335), (116, .attack 414 335), (117, .attack 414 335), (118, .attack 414 335), (119, .attack 414 335), (120, .attack 414 335), (121, .attack 414 335),
      (122, .attack 414 335), (123, .attack 414 335), (124, .attack 414 335), (125, .attack 414 335), (126, .attack 414 335), (127, .attack 414 335), (256, .used 21),
      (257, .attack 420 341), (258, .used 33), (259, .attack 420 341), (260, .used 36), (261, .attack 418 343), (262, .attack 418 343), (263, .attack 418 343),
      (264, .attack 417 342), (265, .attack 417 342), (266, .attack 417 342), (267, .attack 417 342), (268, .attack 417 342), (269, .attack 417 342), (270, .attack 417 342),
      (271, .attack 417 342), (272, .attack 416 341), (273, .attack 416 341), (274, .attack 416 341), (275, .attack 416 341), (276, .attack 416 341), (277, .attack 416 341),
      (278, .attack 416 341), (279, .attack 416 341), (280, .attack 416 341), (281, .attack 416 341), (282, .attack 416 341), (283, .attack 416 341), (284, .attack 416 341),
      (285, .attack 416 341), (286, .attack 416 341), (287, .attack 416 341)]
  ]

def blockWitness (n k : ℕ) : Option ℕ :=
  (blockedTable.getD n []).getD k none

def rejectEntries (n : ℕ) : List (ℕ × RejectionWitness) :=
  rejectionTable.getD n []

def checkBlock (n k i : ℕ) : Bool :=
  decide ((i < prefixLen n ∧ wordBit i = true) ∨ i = prefixLen n) &&
    decide (i < 440 ∧ prefixLen n+k+1 < 440) &&
    decide (fastAttack i (prefixLen n+k+1))

def remainingCandidates (n : ℕ) : List ℕ :=
  (List.range ((shannonData n).log2+1)).flatMap fun k =>
    if (blockWitness n k).isSome then [] else
      List.range' (2^k) (min (shannonData n) (2^(k+1))-2^k)

def checkRejection (n v : ℕ) : RejectionWitness → Bool
  | .used i => decide (i < n ∧ shannonData i = v)
  | .attack i j =>
    decide (i < 440 ∧ j < 440) && trialBit n v i && trialBit n v j && decide (fastAttack i j)

def checkWitnessRow (n : ℕ) : Bool :=
  ((List.range ((shannonData n).log2+1)).all fun k =>
    match blockWitness n k with
    | none => true
    | some i => checkBlock n k i) &&
    decide ((rejectEntries n).map Prod.fst = remainingCandidates n) &&
    ((rejectEntries n).all fun e => checkRejection n e.1 e.2)

theorem block_sound {n k i v : ℕ} (hn : n ≤ 61) (hk : v.log2 = k)
    (hc : checkBlock n k i = true) :
    ¬ shannonAllowed shannonData n v := by
  intro ha
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hi : (shannonTrial n v)[i]? = some true := by
    rcases hc.1.1 with ⟨h1,h2⟩|h1
    · exact shannon_trial_old (by rw [prefix_get hn h1,h2])
    · rw [h1, ← prefix_length hn]
      exact shannon_trial_first ha.1
  have hj := shannon_trial_extra n v
  rw [prefix_length hn, hk] at hj
  exact ha.2.2 i _ hi hj ((fastAttack_iff hc.1.2.1 hc.1.2.2).1 hc.2)

theorem rejection_sound {n v : ℕ} (hn : n ≤ 61) (w : RejectionWitness)
    (hc : checkRejection n v w = true) : ¬ shannonAllowed shannonData n v := by
  intro ha
  cases w with
  | used i =>
    have hu : i < n ∧ shannonData i = v := of_decide_eq_true hc
    exact ha.2.1 i hu.1 hu.2
  | attack i j =>
    simp only [checkRejection, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hi := (trialBit_iff hn).1 hc.1.1.2
    have hj := (trialBit_iff hn).1 hc.1.2
    exact ha.2.2 i j hi hj ((fastAttack_iff hc.1.1.1.1 hc.1.1.1.2).1 hc.2)

theorem witness_minimum {n : ℕ} (hn : n ≤ 61) (hc : checkWitnessRow n = true) :
    ∀ v : ℕ, shannonAllowed shannonData n v → shannonData n ≤ v := by
  intro v ha
  by_contra! hv
  simp only [checkWitnessRow, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hv0 : v ≠ 0 := by have := ha.1; omega
  have ha0 : shannonData n ≠ 0 := by omega
  have hl := (Nat.log2_lt ha0).1 (show (shannonData n).log2 < (shannonData n).log2+1 by omega)
  have hd := (Nat.log2_lt hv0).2 (hv.trans hl)
  have hlow : 2^v.log2 ≤ v := by
    by_contra! h'
    have := (Nat.log2_lt hv0).2 h'
    omega
  have hhigh := (Nat.log2_lt hv0).1 (show v.log2 < v.log2+1 by omega)
  cases hb : blockWitness n v.log2 with
  | some i =>
    have ht := List.all_eq_true.mp hc.1.1 v.log2 (List.mem_range.mpr hd)
    rw [hb] at ht
    exact block_sound hn rfl ht ha
  | none =>
    have hm : v ∈ remainingCandidates n := by
      refine List.mem_flatMap.mpr ⟨v.log2,List.mem_range.mpr hd,?_⟩
      rw [hb]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_range'.mpr ⟨v-2^v.log2,?_,?_⟩
      · have hmin := lt_min hv hhigh
        omega
      · simp only [Nat.one_mul]
        omega
    rw [← hc.1.2] at hm
    obtain ⟨⟨u,w⟩,hw,rfl⟩ := List.mem_map.mp hm
    exact rejection_sound hn w (List.all_eq_true.mp hc.2 _ hw) ha

theorem witness_checked : ∀ i : Fin 61, 0 < i.val → checkWitnessRow i = true := by
  decide +kernel

theorem chosen_checked : ∀ i : Fin 61, 0 < i.val →
    0 < shannonData i.val ∧ priorUsed i.val (shannonData i.val) = false := by
  decide +kernel

theorem shannon_step_data {n : ℕ} (hn : 0 < n) (hn' : n ≤ 60) :
    shannonStep shannonData n := by
  obtain ⟨hp,hu⟩ := chosen_checked ⟨n,by omega⟩ hn
  exact ⟨chosen_allowed hn hn' hp hu,
    witness_minimum (by omega) (witness_checked ⟨n,by omega⟩ hn)⟩

def figurePoint (i : ℕ) : Prop :=
  let (x,y) := shannonCell i
  let row := (shannonRows[(3-y).toNat]?).getD ""
  (-3 ≤ x ∧ x ≤ 4 ∧ -3 ≤ y ∧ y ≤ 3 ∧
    row.toList[(x+3).toNat]? = ((shannonPrefix shannonData 61)[i]?).map (fun b => if b then '1' else '0'))

instance (i : ℕ) : Decidable (figurePoint i) := by
  unfold figurePoint
  infer_instance

theorem figureCertificate : ∀ i : Fin 56, figurePoint i := by
  decide +kernel

theorem figure_checked : shannonFigure shannonData := by
  intro i hi
  exact figureCertificate ⟨i,hi⟩

instance (i j : ℕ) : Decidable (shannonAttack i j) := by
  unfold shannonAttack
  infer_instance

theorem small_attack_cases : ∀ i : Fin 8, 4 ≤ i.val → shannonAttack 1 i ∨ shannonAttack 2 i := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨shannonData, by decide, ?_, by decide +kernel, figure_checked,
    by decide, ?_, by decide, by decide⟩
  · exact fun _ => shannon_step_data
  · intro i hlo hhi
    exact small_attack_cases ⟨i,by omega⟩ hlo
