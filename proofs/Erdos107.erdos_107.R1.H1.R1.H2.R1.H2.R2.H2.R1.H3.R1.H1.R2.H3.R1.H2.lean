import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R2_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R2.H3.R1.H2 (g 10 11 12 = true).
-/

namespace OMA.E107H3R1H1R2H3R1H2

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = false ∧ g 4 5 7 = true ∧ g 6 9 10 = false ∧ g 10 11 12 = true

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n
(n (l 0x4916ae1872564148c520751235f6ae3001257b85d491801bcde460dc981257ab92d5a299fabde9feeb7905132405ef7bd3a5749056f3792837461e2f37a27534681d44915b679a81d449a28734615ef7bc78bdef4615c911857264a15cd92857464a15cd1385746 0x5ef3798eab9d67ef73a0871254a0dd5878cdef975e2b25db7ac858c91516352481944915d67ab004917d9eabcd0d6f7be7fb8de821c4994b679a9ff6f3a05312485948d10857120495ef4127bcf15ef3793a5748056f7bc0125ef00496ac01bdef85d48d805bdef 0x819448c25bdef00496fa5febcd5316da67febcd861c918157def96dda2a1872360048d7d2a5739004916c0257ab9fae3341235ab63ef7387bcdef095f7bd3b5749004915a7fbcde9fb62f00125df04ef7bc12bdef4609cd805bcde0055eac1235ef85d48d23b568a 0x821c48d3b68499f7226a3b547a4e961254c7b6919ef7be3b7568531e9a40127ef4ed61251623454a95d240123ab636ae723cb57a049f7be087156048d5fc01235b975daad8fabde0495f7aafbcde048d5ed061245418548c35bcde11e26ad1857234609d1a061235 0x15e26ae2a73485fab63012bcde4f169253c5b4908d5ead2835464a8d5261b72680d5f7bc0123574ad5d262b759a0495fbe2b73498acd5ea7ebacd4e99d265fbade8edd66801257f861c8d51857468ed52298eabcd15eb37807bdef53169a40125bd005f7be287356 0x861cd5812356f81884d62b548a52da26a7ec89d048d6fa5ebacd4e9a1261b52474a961258fbecd15ef3bdafbecd08d1eac1bcdef0495f7e087256004917825bcde92d59ea3d75ab979e2b61b527a048deadafbdce975e2f0017bcd4a99d25063512095a2ad182734 0x4ed5d28357bde8ed5269afbcde04916f802bcde004afbe3d57ac9355aac57abef976de312a37498add5a17ebd9c0495efc23bdef63af6b23b758a0491eae176235979ef3413bcde8a94d225fdbce97adeb65f7bde9355a2c1245bf82c495c267def015f7bc167def 0x8ad4d1d2a68490499ead3c7a49972d9ea1b7235872d5e801357b159f7bc137def00495f41235df4ed62681237ef4615cda0b51278e951a20b51375ff7a719fbecd4184c901257be09ef7bc37bdef5316da05bcdef02f37bc157bef00977be08712456da2693b6749) (l 0x48d5801256f4a99ce40125de0d5eaf93a674815eaf78157abe048efbc123def0d5a2f457adef9ff62f0012def0049f781245bd0049bbc0123ef81d8495081725861c8d13b584a4ad61260631254ada1243568ab8ad5a2916253441848d001257e9396f365ed7ac 0x8a951a0157ade5316e293c5b4804915be5cb68a82dc4953b576800af7be0b1235975da2c01245d81c48d51956249fb22b51725348ad4de94d7a6c571ade8357bef86cc9140123bf00496fd1825460095ef508132486dd5a0157bcf8adcda12b674941854d001235e 0x8a94d1d3b579a08d77bc2357be86c95ea1b235719ef37a6d78ac82d449035adef97ef37a3db57a04d5eac015def5b62e70237def059ef3401237f4a560d00126bd4a558d01236ef0048dec1568ab4ada26803bcde4a91da23b567a4a95d211a372804917bd8ead9c 0xde26ac0123be004af351a27484b16d212a37484a8dda0357abd4e99d60567abd9fae734578cde05af3794c5b89048d6f41267bd9bdef7a7fb9de00d5eac0127ab08def3c1237df04def3c0126df0049f7c01235d15a2f351827354205c8c1368ab4ace12457cdef 0x9ef3792a67488f95eb54d5a6c0d5eafc0157de004efbe5d789c9355eb26ed7bc86dc96a2a73468e9d5a012356b048d6fe5f67be86dc9622cb57a00ef7bc2bcdef8add62a2b749a4209c4d0837124acdd2412367f821c4d9183724095efbc127bde4615cd17ebd89 0x975dab15d67ac0496fbc16bdef159efbc07bcde82cc4961b357a460d49a3db58a4f16d298fcdae5759e6c12357d095ef3c027def019f7bc2357df159ef360873560499fbd3b57484ad5e6a5b789a8acd6290857139bf9f353b679a0495ef18fbcde00496f02789ab 0x4b169263d568b0def37a1b723604922ae5fd7bc46094d00127bf0049ef40157bd9b5e2f14b589a8f5e2f00123bd93d5f792b379a04915b50623459ffa3351935244ad61292b58394609d5a2b739a095f37c257bde095eafa1b52344e91da0135def4a8e1264e57ad 0x9ffa2f0027bcd00def3401237d8f55ef0067bcd00499fd0956124255c495c679a979e2f54d5b688ed9628567bde9799ef4057bde8ad96280126bc04926ad2c57494f15d264b569a41cd4490623144ad9d612a35488a94da22d54ab0096af53c5b69055eb34126bef) (l 0x15eaf54c7b685356db25d78ab86d4a298eac9d5fef6717dab9c0496af50825348a9cd253c5b684f1ad60157bde04962ac1236ab048d9ee0b12379b6deb18ebd9c56d9e298fdeac095a2f4568bcf531ea254c5a894a8d5a03bcdef97edf7a3db57c08d5ef4357bcf 0x5759ef25d768c81cc4952b573a019f37d2b589a01e26ac0157bc00499ed1b28495fab6241267bc048d5f94b579a1e26af62b547a41c944d1a256882d448c23bcde4b16da27ea8cd93559e91735248f552ae1a52484f1ed24057abe460d4923d78ac4ed9d623d65ab 0x86d4d1c015bde16af7bc236def159eaf857abdf4a11cd94d689c979dab61a52680095ef8017acd86d895c127acd095eaf66fdbce97b5ef25db68a8b2d5a12a36498f6deb0357acd97d9ef24f5bde048ef7a0b2135876c95e3d759b048db7e1b7249091a2ae5d76bc 0x4a2f3d081724049b7bc267bcd048d9f4235bcd9759ef12b57394acd524017cde8acd1e8127cde048d5b92b679a4eda26a5db67a41448d27fc8de0049ef17fde8908d5ef20b5347418d04a2d57ac82dc48d1a273882dc4997eac9d8f2d5a015acde93d5eae1a5234 0x96af796dab9c86dc9a8025abe0056fbc125acd86dcd60157abf53169a27fd8ce0499f793a5768049efbd3c6a499badeb52d7a494b1e924125def9b9ef341237de015a2f52c7a39872c8d54d5a894208c521b325742048d12c8a39048defe0751340095f7c0123df 0x495b92a683992d626a5eb7ac4215c591a24684b0eda12b3758009eb354c7a6882d48dd7fce9d4a960d24d57ab8ee95e4357ade9769e3127354697b5eae2d56ab8f55aad2a573886d48dc15adef048d19e5eb7ab04915ba5fe7bd059eb352a583986949262d75ab 0xdf7bc035bcd0d5ef34157bcd8188516076123099f37a072135821c4d401237e08d5fbd183725424548d1b36295b6f26867cdef9ffa26a1732464ada12a0752364215c522b539a4215c8e06513497d9f393d8a498ad4e294d5c681e26f398dbc9a1e26f793d5b68 0x5799eb62a5346975da722cb58a4b1ad60258abd5faf6323d548b0496f79061345872c9692d5a490499efa2cb47a872c9e81236bf8adcd620b756819ef3bc257bdf97eeb357ead9c095eb365fb7ad0095efc012bde9fee3340137ab5356e281237bd1e2f3bd183746) (l 0x4b0ed623ba57a5fab23435acde93d5ef96e8bad015efbd7eab8c8ee96264e57ab535edb21a52478f55eac347abd15e37be3d589c0059f7a0b725882dc5624e568d531ee254d67ab0056b78157abd67eaf3a2d548b9759eac127abd86e895c1567ab0095f792a5639 0x499f90827354ad5d2807cdef0d9f37c167cde46d5ca40137ef5719e2e5c768b4e99d653b674a8ad8e692b683a46ca0e4567cef08d26ae2b734881d44d856bdef095f3be4c568b63af2b50612358faeb360a5124015eb350825140049ef91a374882c84de3e5bcd 0x97edf395c6b8a8fad6b53d7a498f95a352c5a39048daf4567bcf4f56d265e768d97eeb397fcd9e8f6d6b12d3a898b6d2293c8a490055efe3db48a4b5a1313d684c4f669301258bd8f5dab25f67de0d9f7bd3d579b0499f7e4d57bc049ef364d568c46498d2087236 0x8d5f78057abf15af37a3db58982d51e93d7a6c536adb11735268ed95e97fbe9c8adcda93a5649004d5f60b524715eb3bc237acd4a91ce55e67ab97ade340167ab006af786bcdef8ad59ea2db7ac04d6af412abdf04aaf793c6b594b1ece53c6b484b15ce5061524 0x4619c962b349a8ed96691b382963af2752d57498f715ed3d5c4815a2f790625344ad1e692d5b480048ef0012367095a2f128673404def790857264209518789cde4b4ee2401245a829448d2a47384b16da60b71280049afa0b235746895212a67388b4d5ec0126de 0x420d4494d5c898f6d1f01357bd015ef3d3d574c0048db41568bd09a2f3e2d759b8f5d62c025bdf0495f3e3d756b004a6ac01267d00495b63b756a93562f0057bcd0d1ef342368ab63ef2b92c6749818c514027cde465588d19572446d58a52b36495315e6d183756 0x5a2b352c6a398a94d24025abf5759e721b225708d6af4127ade82dc5a11a57294b19ce41235de8b55a2d2d8a49872c9a826bcde976dab02358ab97d9ef4567bdf8ad52681236de055a3792b57484b1a128016def8ad51a21db25a055ef7c1245df67eb73a2db47a 0x468e1252a57680048f7835abef5fefa766febcd0deb3793c5a694f169217eab9c86948e14d5b89935627015abde41c548e3d58ac93562ac12349a4f629320b71358adce28567abf5b62a70025ade06af7bd2c8a4986dca2a5d68ac09af7bc567ade9799eae2ba489) (l 0x4219c4d2b583a0d5a6ae2b368a048d158157cdf4ed2268567cdf015a2ae4e57bd4b5ad21085734095ef38567bce9799ef001cdef8588d153d574908d15b0357cde46890da3cb46981d48d0257abf8b54ead2c4b6882dcd612a67588b2cda20b72688b595ed1a2839 0x48ef3c0357bd832c95c02357b008defc2357bf8b6d6293c7b46872c95e1b723804def340267df004959e2d756b4b16d265f78bc8adda292b67394ada0e43568cd8f55a325f78de09f37be2e68bd4ed59262e76bd4209c525e76bd0055fbd6d8c9a0df37be5b769a 0x1af378015bcf04d5efa6ebacd8fad5f62a35688fadeb40236be8f2d6281237be0499efd5d6b8a872c99e6fbade0d9eb363b649a8f5962c167bcf63f3ab40257ef4ad5da027bcdf9bf5ef25f7bcd53569a22b348a8f2d1a057bcdf8b2d22a3cb48a8f6d1ea5fb9de 0xd6af7a3d75ac8fb56b0013def048eaf40267ab4b5e8e4579def535eda64d569c869c9221a72498ad4d287abdef049aaf456acde979eb352c7b690496afa5e7abd15a2b361b526786c962823568b08d62f4257ade86dcda25f6bcd04915ae7fb8ce8ed922a2d568c 0x8b4d6ad2a37589ff6f7a3ed5ab0d19eae5ed78c976dead3c4b895356e314d7b8c02af7bc3467ad0d6af7c15abdf8f551ee0b51475feba724d589b86e89161b547a04deb7907152697f5eae1b327a8f995ed2a57348f952352a57460d5a37a0b157a4f569251a3829 0x4689da0035abe418904c035ade41cd45a3f57ab82c95ea2e57ad015eb7a3f7bde82cc95e3eb57b86c8d9c25abef8fd5ef906251408da2f62d67ac8b5962d063514468a1264f5abe9faa7353c5b899396b365fe7ab535ee254d7a6919eb378568abe04d9ef80157be 0x465188e4e58bd055ef380123cf8adda681567bc81448d15d6c7b97daf798fbcad08d15ba5fe7cd00495f20521340048d163b589a01737bd3d5c68004973d2d3b688fd6f7a2db5689bf2f780126cf095a6ae1723468ed5a683579ab055e6ac257cde096b3797fbc89 0x49166d7fbc9e08d9ef50817564f19d6509251308def7801236e46c98e508271508df3790935125ba32752b5649008dfbe3b769a8adcd292b564a8e1d1591958240d5f37d2968348f1d5a25f78ce0059fbe3e68bd8f9daf66f7cde0daf7be0731264a59cd0057cdf) (l 0x67eb3794d5a8c539f6321db247872c91425adef8feeb780357bf8b5d62e0b21575356a701357bf872c8dc035def0d62f3d0837565759e2c068bcf8f5d5a12b389a46d18a41268bd8f5daf12c5b4a97def391b25498b55ef25fd7de08def34368bcd57af6255ebdac 0x8ae9624256abd08e2af42347ad0962735071235159eb352a4839004ef7c137acd8f5526d5e6b7d97adab61cb28a575aeb15d6b7c976d9f26fbcde876c9a92c6a494b1ed262b649a97da2f15d678c5ba2e763d768c8b6d1f20b51280d1a2ae4d567b832c4960cb357 0x469609a1b738a5b62eb1063524004df7a0b71384e9a1651a5824468d4901247be4b16ce4568abd8a9cda25f67ab0491ef406bdef869c919071536876deb0128abd979e2ae5ed6ac979ab354d679b4a959261db5ac016b37a1d52ab86d89ea285346049eaf8258ade 0x4ed9d6a3ed7bc8b551ed2a45684a8d1a12b35898ed51a21b538a0eaf7be0742364f56e250815230056af43579bd8f6de323e57bd049177a0a12354611c992d7a6c9396af52d476c4f169a21b52368f59eb01357de575ade8358ade019eb342367de4f55eae5d68ab 0x49aad2c5a488b55230012abd468d51918253682cc49c01256b8f9ef352b356800deb352b3768095a37a2e548da7eb3792a67590056afa3eb5ac8f951ee3eb47c97edf363e758b4f1e9a52c7a69539f2361b537a4b0ed263e75ab5759e6a5eb8ad004defa3e548b 0x8d15bd3b684a8f962f62c768b8f1522c0267bc9395f364c567b9f6e2692b473808d737c02cdef8ad4d210625130095ef12d6b58004b3bc137cde4b55ce67cb89a976e2725cb69a8b55ead0a2316016afbd2c3a8908d6afa0a31250048d6907251686c8de9172546 0xdf3794b576852d5e255c679b4f5b1654c57688f1d5ae3c758b9b9e2f41367ef81849151b58291e277bd6d8b9a048db3c3589ab8acd5a02367bc4ad9d201789ab4215c925e67cd4ad2268015cde8f6d5a00137bc04916f22c357b4b571a118672404d9ef13d5b48 0x5bef268136bef0d9ef3412356d0495f365d68bc81c495a7fd8ae4259c493d5b4a8b1d5a11b384946c9d263e67bd4209d591b27398b1d5ac258bde9ffa2f52b37594619c8d4c578b4ad58e8017bde86dc8e54c576b85488d11b37298f1d66e2c759b8f1da69083715) (l 0x832c55d3d7c460562f34058bcf5366eb02389ab9bfa2f18fdebc86dd6692d9a4c4f1a1293c8b4a0048dbe6fd8bc8b9d5b53d564c8ee1a6a3e756d4b559312d479b8fde37a2d735b8add5a81268cf875d66e1d726b1e26f7d6e8d9c08d16f62d78bc8f562f23d75bc 0x4d1eac1368bd97ad9f42568be579aeb52d6a5997f5ef8568bdf9759eb15e678d8f5a2b0367bcf97de2f8135bcf0d6f3bc07bcef004973402357f015ef7e1db27a97edeb93c476997edeb12c476953571a4357bdf01177bd2c3a578b6cd1e2cb357008deae3b749a 0x97dab798fde9c4b628e52d5a394b2ad25194624056afbc026def8758aae5e76ab5799eb0568ade86d95e94d796c41c94d26e78ad86dda28278abd08d1e6a0b5267876de259fabcd0096b3528674641c54d012568b09e2b7a3a746809eb37a2cb5894695ca23d657b 0x8f6de260b315782c4d5d1a352886948e40136ef8f995f54d8b9c5359e700235df4f56920378acd8f9d6b65d769b8b5ceae5f7abd46958921a7239468dca41367de469a09001357f97ddaad071325875cead2a35460d5aaf4136abd059ef7a5fe7895f6ae24025bde 0x8f959ec24bdef42895252a3559048eb790a25688f695ee1a546893d6b7a4f5abd4f12da4345bde868c9152a35678f6d1b01245ad97faaf63b547904916ba4e58ad8f9d5f53b5769460d09a1b534a53629b21a53470d1ef793c5b8a4f16daa3ed7ac004db7c3567ab 0x8b8d5f4238ace4f55e713d489c45c8d180357de4689ce62b735a4689d262d65ab46895247acdef4f1ed612a36580d2f3798eab9c15e273a4e567a008eafa4e58cd8f2d5e42467ab872ce293c5a8993959ee3e78ad872cda00357be0d5a2f93c6a585395f353c7b48 0x8d9eae2b657a0159eae2d58ab8b562b00126bf0048dae0cb568099eb363fd57b8b4daac0368bd08daaf61d235746894d22cb38a468a0da2e37ad8ffaf363fe57b4f1a9660b61278bad6b60b72354f5a92479bcde46894d91835464608d195e677b008df78237ace 0x8ad5a6908574646c95203469ab009a2ac045bcd00d6af51a346853aae3005abdf97f6f7a0a51288e9519c0125af4b0ee250825134f5e9a62cb3478bad6b23fbace096f3be05212482884d61a23454f2ad192b354a00496b405abde4f51db22e54ad46891a5172536) (l 0x4619cd00167bc048d1723c568b09b37be2c657b4b571225f6cde4b0de6d2b37488b962f52b674a4ad9cea0623454ad1ce64e57bc97719ed2d3c6809737be2dc5688f159ec01235c4b5eda056cdef015ef395d6c7a05b37bc2567bc8ad9228012cdf4b59ce40247ab 0x979e2f15e67bd46d9ca51867359bf1f361c7236871c9613d6b584f59d6401236c0d59ef22b369a008def12d8b4a8b1e268789ade008d5ba06134500973bd1b4829055f3bc15cdef4ed1da012345e0d5a2f03468bc5295da52d6749049a2ac1357bc08f37bc35cdef 0x8b5d22e5d77bc831cda23f7cde831c48e2c736808d9fbd2c675952d5d593b564a8b1d6691b26498b1962d2867350d9ef791b583952d5da40357ef4ad20e40127ce059ef7d1967244205cd12d6b5a8f9e2f52b36594ada1663c658b52d5d6a1c726b4f15e6e5f7cde 0x4f561300357df0055f7d3d479b05a2f3e1b734996e1e692857568ae1a696fdeac4ed9d663f57de4b4de6e2d76bc08d9f7e2d38bc00e2f3e3fd8bc048df3c1269ab875c96e2d65bc4ad58e62d75bc4615d5802357d049a3363d68bc8f596f10b25490496f353b479a 0x8b2d1a12c5a895fef6781245cd86cc9a13d7c588add1a12d5a48976e2b12d5a89539f6722db57c004a2ae0cb237008def60cb137872cd5d6e8bcd42054900137bf5b5ee70123bdf876ca2a1db38a4b59e6e0621348b5526c258bcf162f7be3f67de4b561313d9b4c 0x97edef23eb6ad08d6f7a1cb268004dafe3cb67a8fb55ec1348ab579b5f12c583a4a8e1663e768d4b5a1281267cf099ef3e5e768c049af3c356bcf42560493c5b9a1e26b382568cd86dc9191b37280da2f3d2c8b9a4b16e682468bd535e6314d578c53229a52d4b8a 0x4b568f21a52690056b352c6b490495a695e6bac872c9622a75688b6de254d5b6942c4914258acd08d1ef52cab3641c491812abef0962af823568a08da6b42369ac8b2cda51a462993562b00167bd056f3be4c568a86d4a692c8b4a85d4d192d6a494b59d663e568c 0x491e6a2a536700d17be4e568b16b37bc1256ab8adcd1a6ed7ac5395e352c6b394a918e52d6a3915e2f3423458b0492af61cb249875caae2d78ac875899d5e6dac4b5e0f20a1257975da294c7b8a979af365e67ad8ad52250825164a9a1652b675a8add5a42567ab))
(n (l 0x97f5eb25fd8ce4f5a9721b536786d88d61b52498f562ac1357df4695c903569bd57db9f54d8a9c9fea37919672304e2af4358abd8f59ef21b735a42849190812464b629311a38265beaf7a5f78ab4e961195f67ab4f5ad210a23464a958d22973454b5e9a5082536 0x4f52da218734615e27be5fdabe8b4d9ea3d567a97e9ef41235af006b7bd4ead8c8f5626d4e7b8c57f7aad7fab9c8fa95f63eb45d57f7a30345ade535e1b01247ad048d6b81347ad9355a6e4d569a46920a52d689c04d6af93d784c86d49293d689c41c55198fabce 0x9b9eb363e568b048d62e1cb568579ade81567be5b1ee280167be9fb62ad2c6a594acdd6a3e76ad8f5da723b75698acde243579ad976a26c37adef420d491184723420508e1b548a42855a12b354704d6afe3b54698ed519e4d768a0d1f7bd3d4b8997eaf7a3ba489 0x46898e62e76ad8b9d6b4267abd004919c9bcdef099eb792a47360d5e6f801abef97aa26d8fabcd0d1eaf8345acd0d6b3bc378ade006f3bc578bef4f12e2a3cb5894f12a259faecd8f151e93c4b685315da93c5b468f99eb436bcde579adee1a32480d5a33a5c769a 0x4b4dead08351442054d20b72388b9e2b62e758b00d9ef93d6a594b16daa1b2456009eb7a2e657b0099ef8235bef4695ce21a23488badeb4237ade4689cd92c6b5a09ab37802357e971da293d68494b16ce22d76ac4689924268acd8b5a2b00267de4e95d1a2e568d 0x832d5ea0b357a975deb00367ab4b169a23b757a8ad4d9e2e5bcd82d449a1b235a8ad55ea5fe7ac81d451a2d589c8b95a313c68498b6cda22db35a8b4deb23cb5694b0ee2a3fdbce8fd5ef51a26384b51ead0a3512468951a2ed5ac4688d191a253800962f50a5712 0x8deaf4234abd468dda12d7b894b56e267fa9ce016b7be2e54ab096af7d2d4b894b52da108471282d4de82347ae8fd6af92c4b894b12da53cab690d19eba3e567a8ad4da22ba57908d16ba2db78c00491ea2d547c0048eb9182436935626a3fe5bd4f529b11a2869 0x159ef62dc57b0159ef20c257b97f2f792d5b688b159ee0753464215d58057cef0d173bd0b12359fae2b42468bc8b711a22dc57a8bb15f43479ab048d16e2a5479095e6ad7ebc8d5f6f2697dbc898ade268057cde5fef6242345ab09626ad8fbc9a1e26f3478acde) (l 0x97719ea1c527b4b5ece412cdef87089ed3c479b08d17bd2a57698f715e8357cef0d5ef381237bc00f37be3fcbde8b1da680135cf008d1722c548b015a2f02368bc01b37be3e57cd42498527fe8ad15a2f380125ce5319e2e2b589a93d737878adef4b11e6c01245c 0x4b5acea1c759b4acda692c379a46d5ca21c72685baf2765e68bd871c96e1c735b4f19d251968248acd6681236bc008f3bc023cde00da2f23dc67a8ff15ed1b23578b719ea2ec67d4b4ed623fc57c8acd1a23dc56800d5ef23cb57b4b62ce81568bc005b37a1c627b 0x4b5b1660c712609a2f78026cde4ed5a6a3e78cd09633bd1b274a42494513c576808e2f793d6b5a004d159086712425584e2e75bc8b9e3362c735852d5daa2c758b979e3352c579b004966c067bde08db3790837258f996f01257ce4ace1292b67594b5ad292b3859 0x48e2f52d579b5ba366a2d736b08e2f3e2b83494ad5a6817bcdf4b1ad2a1d7268008d59d2b46395baf6b25f78bd5baf6702467bd4219c94258bcd42c9450268bcd5319e68257bcd5359ef22b748a04d9f7c1368cd055a3353b685a4b4f1653c674a4b19d60367cde 0x9fee2b10912458b6ce296f7bde5b5eeb20b11578edd1a8125bdf4f5f1691b48398b996340129bd875ce6c1268de8b5cd301258de53a6ef4789adf0da2f39195823048d26e3f68bc46d58e608714600d9f7c0167df86dcd662d68bc4205cd63b859a4a8d9663b856a 0x97dda303568cf0162f353c584a5ade6692d5b495355d5827bcef08d5f3e2c53684f1ad292b359a42448d22db468004af3c0345bf00d16f40345ab539ea314e7d89004af7d5fbdac08d22ae7fb89e5faf6b14d7a890d1a2f41259ab051a2f52c689a8feeb364f57bd 0x97f9ef003456e159f3781238ab979def42346ab08d66ad3d6c588f6d9f23eb6ac0115aae3eb57c97b59f0125bcf049ef7c235bcf4b560ea0c7258005ef3e6fe7bc9bedef13d6b8c4b0e12a3b768a8b5d9f13d684a4f56e6919362404daf3d5f67bc53d5ef0137cdf 0x9e273e2cb35882dcd5c278bce04ab7be2da57b8b6d62423589a09626f50a1268049eafd3d6b4a4f5ad653d6b4952d5d652b374a049173e5f6bce93d62f00135bd0d59ef54c5b6a87549ec1567bd57db5f506132586cca694d678b4ad20e8136def055eb38123aef) (l 0x4926b4156abd0491a2812468b52d5de16eab9d19eb7bd0a123404e2b785789af868895d2d8a698294d24567ace005af3e5eb79d4209cd95cab7b04a26fa5e76ac4b5a8f21b72574b1e11a0b125a42894d1082734869c96023469a86d49a14d689b8688da42589ad 0xdaaf51a6724869c8da18724508d1a292c583915e737a1c527a9395eb25e67ac4716ca12d8c39005afbc125ade8b6cd152d8a3c42048d94d678a86d55ea4e568c832c99e5fb8de009177d2c68395355daa2d638a4b524f012469a0056afc124acd8b2ce261a2249 0x559f7a1db5684f5a9615f6b7a0059efd3d57484b522723eb7ac004d9ee1db368869d5a0356ade86cca28013bcf4284c912d5a4c4f9a9752d354c8f996ac37bcef97deb7a6d78ab46958a412346805e2b790823464f56da51a5829469a0a51a3824874c95e071236 0x4a8e1a53d489b4b5a26c1468de8f951f65fe79c8f952b52d4a6c4204c9a1a53898fad1f65fdace8f552280136bd0055a2e1b523504d9eac12456a82d84de1b356882c4d6a1a736886cc9261b568a82d459c568def4b59cd52d489b8f992355f6ebd579a1f52d579c 0x4f62d193d7b6915e26ba1a52368f5da2801abdf86e95e61ba235051e2680137df97e9f7817adef53976324d568a4691ca13d47ab8ee91e43789bd86e8d5c13abde04d16ac347ade004d6ae5ed67a004ebbe5ea7bd04d2afa3b748a8f962b55dab6c86e8d1d061423 0x15e2f7a3e589d97edefa5f68cd82d44d93c6b494f1a9220b526a97adb341236be05eb37a2b358986d88de3a74568f69e322a3589048d5ea2a34698f5d6710a25460495eb52d457c05e26b013adef86cd628137abd116f7bc345abf4acd5a53d7b49535ee721b5238 0x97ae2703468be93d5af15dbc684f1eda61b52484f22d18135cde53629a56eac9d979e2b12b57695395e2e1cb589539ea365fb79d535ea313c7a4693962ae4e589d97f9ef96eabcd0d62af812369a872cd693c685a004d5f81357ef82dc568123567979da2c0135ef 0x8adcd660872358b54d31295734009ef3a072125015a37a2d38ac04d15b80567de5316de879cdef832c8da0cb1670d9eb792c3b590099fbe0b1267048eafa2a34688fad9f64e56ab4f1eda13c4b7a9faa26d4e7b8d97e9efa3e548c939626e0a12384f129a00145ef) (l 0x49a682367be8b8d5ec36bcef00d5a2d1b2736979db360b735a8badab61cb36a82c4d9c236bef8ad8d5e2e67ad468d5222cb35a86c95a0012ade095a33a5e769d4b1ad652c6b488f5d5ed4b586a468d9263a7569975d9ee6e78ac46894e62d67bc4695ce62e657d 0x4962e3f75ab4b4edaa2d358b4b4e2ac348acd0d15b7c0358bd4299c492d57ab8b5d6b22ed67c4b56e692d5b4a814848d3b578a4ad5e2a6fd7ce4b5ad250a2513008def80358ab82c85160b225708d62b00124be468a1192a38464a960d93b574615a737a2b7789 0x8ed55ea0b61258ad8dea2cb37a8b94ded2c7b484b1a9622eb57d4b1a9212c5a3897ada365eb67a8f95ead2b67388f55a6a3d549c15a2b3a5ed7bd8b95a2d3c7a48975deae1b248a8b6d6b12d6c58832c49a3fbcde00da2ae3ed5bc424a1582368cd8b4da2e3db57b 0x932da2a2e57ab4b0eda62cb5790916fbe2eb57c8bad1f21b269a4b19d6e3f57bc08eaf791a236886c91ea3feabd8ee9e2401237a86891a002abde091eaf82479ad8bad1f63e5abd4208c58012aef00496b8247bde091eb7a2ed57c8b55ab22d568a97f5e261b236a 0x97b626e3f5ade8b54d282abdef8b5522803abdf08eaf7c247abf5355e253eab6c4b4ee2a4db68a81444914d7b6800491ed4cab684f11da20b267a420d0492c4b8a420904e0b57894b1ed182479be8ae8d1e2ba47900aafbc012abe099ebbe1a2349814448e2e547b 0x86d5a69085736015e6ad7fbcad0d166ad7fbc9d67ef3792b354886de2690b57395fef22abfccde0116f7834bdef08d2afc012abf09177be2d34ab08d6afd07253608deafa2e345d82e848e3fabde8fe95ec0123af82e84962ba38982e849e0ba25708d16b54e5d89 0x4b5b1212d6c7b831449a0c51238fd737a0c21358f1519c23467c4f6f1a21dc35b87709ee1dc57a8bb0dee2dc37b8b70d6c0235bc08d16f01345bc04df3bc035cef8718d6e1c235b8304d6c1235bc004d6f22c635b08d6f3a5ec67d579b1f4126cef57ef274015bce 0x48d5b20c51364f5b1220c51344f531a002345f57db37a2c648b00495b20c61254b19e2d4d8b9a8b95f351b284a8b15a2e5fe7ce8b962f23e57bc8f151ed4c679b4b19e292c673a8308d162c54684b531a20c512442518496d7b9a93d5f3a5ec7bd00d173a5ec7bc) (l 0x5737c235cef0d15bbc02356f97d9f340235cf97f19ec1368bc414484e1dc56883055ee0c12358770da13b6748418488e3b54590d1737c1468bc08d173802345e87715ee0c13450096f397ead8d8fb19f40236bc4b55da63ec57d830c494127cef049ef3a0c6135 0x4219c563c659a8b1d158136bde0d62f7802367f4f5b12412456c8acd1594d5c8b870c91413cdef0db37be1dc23b83048ed7ebd8a8b0da2e7ec8bd8308dae1c236b4699d623fc6bd4acd9222ec57b87095ec123cde00d9ef00136bc46c8e6a3c657b8f1526e1c528b 0x8b215ae2c756a08d5f381237ce4b1626e2c7468099ef7908372404db378358bce8718a2c1256ef0499f3a6f78cd4f1a1661c736b4655c8c158bde871ce6e3c749b831c5a21c7368871da2e3c768b4f571261c7235871d5a017cdef8f9d6f12d5b3a871ca2d1b3859 0x8de2682369ab08d177c2345de08d16fc2345be08d15b423456b05e2b34178abd05e273415789a04d15b41279ab049e26812589a0495e6812345f048d17412345a01e2b34078abd01e273405789a0095e6a2e38bd8ff9f362c358b0048f3a3ec7bd00def796ebcad 0x1e2af78789bcf1e26b34789abf1e26af8578ade15e2b34578abf15e2af8578abd15e27785789cd15e26f85789bd15e26b45789ac0de2af43789cd0d5e2683489ab0d1e268345def0d16f34345abe0d16af4278acd09e273425789a09226ac2479ab091e2682469ab 0x5355e2d4d578a5355db14d576b5355da14cab695315da54b578a52961a54a57895295da14a57564f2ad253a58694e95e253a57694e921a53a47894e91da52cab464b2ace52a48694a91e252a47694a915a52a37694a8d5a52a34694689da51a2569425a049086723 0x8a9d6262a73698a95e262a54898a951a62a53698a8de262a357986c8d160b134563f7a698ecd9a63af6697fce895ff36257fbe895fb36257ebc895fab2257dac895f2ae256ebd9a5b22e696b899a5ade2694e57ad5355ef14d57ac5355ead4d579c5355e6d4d579a 0x9fae2b27eb89d9fae2727db8ac9f6e2727da89c9f6a26e5ed789976de265db69a9769e265cb7899729e265ba78996e1a6a5b778992de26a4b769a92d5e264a57898f2de263b789a8ed5e263a75898e95e263a54898e951e63a54698b2de262cb3458ae8d162b5789) (l 0x8f99f34026cef00499f26ec7cd8f1966c0456ef4b4f16d2938358b1cd662c735b8b99f351b56494f1626e2c839b4b0e26d1b264a46d61293d5c4a46ca5292d5c494b5726d2c5768831c4960c7568009ef7a2c736b9ffa2b27fe89c9ff626a7ed8ac9fb62727ed89a 0x8adcd150b682442d9d250b674642d9d163e56bc81d491a5fe7de04a2f354c687b5bef2b8356bcd049af34358bcd091ef3412468c46ce0923d64bc63f36697ecd9a875d6f10b152442d58911b5624008d1743468cd831c9a12c37684f5b1292d6c494ad652a7dc89b 0x875cd6e1d736b4f5626d3c469a5bb36690817464f561ac356bdf4acd9293d589a0d19ef66fd7be0049f362c758a46d612508274681c915a2d35bc42c984e2d53bc8b55af12d47bc004926d1e579a46c9ce22b579a875e2f22d73bc8f552f001239b8b5ce2c1267cd 0x4f62d268fbade4f62e6a5f768b414488c123bcd4215c563d649b4205cda0632458f5d26c03456f4b16cea2b856a4b1acea7ec89a4b4d9321b729a4b55cd91827238b5ce6e2d769a81c84912b58364b4e26e3f78bc4f1ad694b585a8f1d1a017bcef049a2f15d68bc 0x8b6d5e8035bdf832c49e1db57a04e26ac1589ab04d62ac0137bd8f5d62a1db2588b562f21d535b97b62f25fd8bc8b5d26e1b769a4b26cd22b859a5bf7a711c2469875cd614b5869875cd314e57bd4ad62240236ef05a2f793e584c04963bc268bef42454911b5749 0x562f40356df8754a2e2d7456531ae6a3d56bc4f5ae6a6f7bce0d6f37d8fbdae8758a2d4e7d69091a3357fac9e008d16e5db69c0d5eb3e7fb89c0919efc246cef4b11e255ebd698edd1a01467bf051a3363fb45b8fed6b23db45b86d495d3d7a58935e270023bdf 0xaffb3793d6a7c4b0dd263cb47a8fad9f13d678b4f6f1612c8b3a86dc9663e758d5bf79ed2c584a5799ef18ebc9a9ffaf7a3d658c19ef37c1368cf4f19d60156bcf4ed1a681568cf4b5a0e92c683a0562f3c37bcdf4f62d292b57384b5a2693c564a4b55924247def 0x97f59ec56bcef04d9ef64d56bc5316e6a2d734500915bd3d679a5322e6a3c549a8b15a2a2d538b86d626a5dc7bc8754a6d2c9b4a00926ae3ea67d5feba263eb57a4b0e9263eb4cd872c8e8367ace872cd60368def4b5a1660cb1368fadf361cb37a4b0dd6a1cb47a) (l 0x86c8d621b724a048e2fc1268bf53eb1594f675653e2d594f9a5653ead594d9b561e26b3e4c569a97fa2f25fc7bc93d5ef23fe7bc5ff7af0578bcf0d16f3c256bcf019ef3c035bcf0096f3e1d627b8f592315f6d7b8f5922d5ebd9d86108d15ebd7c004d77e3d567b 0x42494d25d789a0496afd0a2734576ae301289ab04da6ae1b726942c495e1b625a97adf361cb2698b291a012acde86891a42467cd4309520125cde41c55582569bd8b2d1a42347de8b6d1b22b758909626b1071236428d5193c8a6986dd5e90a1247428499c2589be 0x5bab67067acef4b520f14e579d46958d21db24a4b128e60b62579fb6f367db8ab0492734168abd46d1dea0b1249472ace62d746b9761aae1d7258424d1e22d648a8b592ae2d539c8adce265ea78d41c48d0125aef97ade325eb789861495a1db267972de285789df 0x48d1a80267cf97ae3357fbecd4b520e92d9b3a4b5a0f12c9a3942855a61853464b5a0e65e77ab0096fbe5ed79c42890d92d573c8b5ce2a7dc89c86d49a64d769a0491f7a2d538a42848da5eb7bc52d9e2a1d5267055f37a7ea89d872c9224e58ac42894e4126bdf 0x5759e2802356b004d6fe5fb67b4f55da55f6e7e425588c137adf875ce294c5b678f99634367bce876cd6001789a0da2b381259bd874caac17abdf01e2b793d5b4686dcda9081716468d8a53d574a0095a3e6f7ade874c99d3d67ab875d6ad0a5623428548d1a3724 0x4a95e240136ab05ab7bc1247cd869cd6013568b8694da23a556896d9e253d67488754d9d3d67495759ded1a342904d6f781567df4ad5da80168de4fd9dfa3e748d0d5a7354d6a9c004db781368de4ad5cd92d57464ad5e253d57688f595ea1db23682c48d93d5a68 0x82849152d576c051a6ae1b325a4b569b12d456c45cd0992d356c04de269071324009626834589a57f7ab83479bd57ebaf63ea47d468d1a54e5b7d4ed1e2a4e56ad00523783468de04d6fbc135ade8e9d2252a3746468d8a0348abd468d8913c6b7a468dd621d357b 0x87548dd4d598c97eda721da57b86e8e253d5b8c86e96253d5b4c82e855d5cab68472ac913d5a89876d6254d7a9c04d26ad1a35260d1aaf67fd9ce04916be3ed47b57ab6321da24743568961da23587549290a13268754ead1a34264695c8e3ea5bd4b4edb0013bde) (l 0x41c95191b452746cd49c12368a008efbd072556874d9e8347adf868d5e4013abd04eaf7e5da67a8f6d1a12c5769876cd681358ad86ccd5d3d4b8c86d48e61b5789428d0992a358982949221a534904d6f353d7b468f551a11a4628469188c015bdf8ed52263d548c 0x95aac158ade04da2f81368ce055a3381568be8a8d59e3e76ac4acd5663ed7890d9eaf4135acd9ff62701237ad8f5966c123abf86cde261b32678b6d15a1b22374f5ad723da58c8a9d5a4368acd4b5a9323e767d8f5e2703579cd42894d92a45898f151a52b458a 0x86cd228017ade059eb795f6e7b868c9266e78cd008d9fa5f7abe86d4da20652348f162681235cf8f95eb13c6b8a86c88d65feacd82d88d60b616756d9dea1a5348869892412356a82d48da0a523686d59ea1a52464f159241246ab0d2b378123568979a2b40136be 0x632ae681579be872962401acde46914a20b124597ae2b15dbc8a576f1e93c7b8a53a2e754c8b6982d48e23c548a8695e255dbc69872de2413bcef5faf2b63c758a5395ead3867464b1ea241234ab9fae26a5fe7ad051efbc348abe004d17e1cb2470d62fbe0b3256 0x82cc99d2c7b5882dc9aa2a345686dc8e93cab580da2af81268be048e2f97eab8d8f29e263da468048eb3412367e0dab3793c7b598edd15a0b324586909a20b514a87151e8347bef86e95ea0b523404eafbe3ca58904eb3790a15679395b3412348a86e891e5ea6cd 0x4f5a9326e7abd0159fbe2e367d8b8da363fe57d00d9f791a58394f569311a354908d66f62e567d4acd56012459a8f2d1e60cb15a932de244bcdefa7ef37a5fb7ab93d5a6a4f58ab22f37bc3579af0491ebe3cb78a872c8e15f6b7b57dadf13c57480115af8126abe 0x8dab7a3e78ac00491a21b238a4204d1a182346004a26a5d789b46958e51a463901e273d38575600495a02468de4a59cd91a56498f5deb22e38ac00e2b363fe8ac4695d252d68578f592722e737d00deb38037abd8fb55f53d579a4f55d182569cd08da3782389cd 0x4f5a16a3e76ab4b0eda92c3b464b0ed220b7368009afbc26bcdf09e2b3802568b08da3382368be979a2ae0a756801eb3798fbe9d979e2758dab9a4f561293d9b4a979da722e548c8b9522c0567be4f671294c579a9fb2f353d5849829c4e21a63480d627353d8b9c))
(n (l 0x86c91a25eb69d5fefab42468be5b9ee740258ac004d16e3c756a4b0e1a92a58468edd6262c73465be2eb54f578b4b12daa0b71244b22d1a5f76cd4b16e294f57cd82dc9692c5b46008d9ec067ade00deb7a4cb56b4695d222e368b00d9fbd5c6b9a4b0ed6a2e768d 0x8ff5ef23f757c46899212d3b5a8bb5ab21d2367004d9f62e68ac4b562ac358def818c490358acd9b6def26d77bc8748ead0a13464689d193cab488bb5ef20a7146464a0d00789ac9ff62b22e638a8b98e2c0456af9bea2f12a67344ad5de00268bd04d5b7e6f78bc 0x832c48c0368cd8ace268238acd8ad8e2a3ed67a8fb522a2d637b428a158368abd4b1adea2ed7ac87495ed5d6b7b4b59e2c0568cd0099ef63d756a4b56da52d5b464b56da96d8bbc5ba36b12b386a008df7d0a23148b5da30268def4b5ad653d68594b4ed662d357c 0x4f631213c8b494b1e9a22d569a4ad9e2827adef8fed5ee0b33578accd5e2eb78904d9efe1cb3678b2d9ea1b2368008da352867368b6dab22db36a82c88e82367bf57d9ded1a23488b6cd622a7358976da322db35708d6f7e0cb2688b2d5a52d3c58832cda12c3568 0x9ab7be2db67c4b4e9612d6a588748dae1d237a4b4e9a21d235b468d9222c589a4b569a22db37a97ed9e92d7b488f5d270568cef8b559ee2eb67d9bae334268cde4b0e9612c3a680049a2a1b2356095eb38057ace4f1edaa2c567a531adea2b534697fa334058ade 0x8a9519c035bde41cd04a5db89a8b6d1e53d796c8a94de403abde8b559e802357a4f1ea251a37695362db0235acd091eb362a438946890e13d8a6c8a9d1a4035acd4ad1da22d536c4f59e724e567d9769eb15cab7a8b8d6b62ea47d8b951f62b54798b54e6d2a3789 0x8b995f22e65bc9bf9ef53b68598fdd6f001367f08df37d1b259a82dc4a4468bcf8ad5164789aef57d9ef52c3758091ef3c789cef0049a2c23579a8ba96f42579bd5feb6715fbead008ef78023ade008eaf62ba35782885151a25674209c5907231408d6b780235ab 0x4b129a20b524a86cd1691c2b694b169a61b267a86c91692c8b69872d5e52c3b57468955c0167ae8b959e803abef08eafbd2b478a4ad1cda2c5347539ea265fb79e5315e265eb69a539e6354e5c8d536f1a60b23458fedf352c378957efab17fac9d004df3d1b3749) (l 0x4f5e9194e7a9d535e9a16e7acd8acd5e63fe67e9ffa7362e367a8fad9e92cab488bade3608512408d1efa2e589b119ef7a2e748b8b962b65eb89d0922af93c5b7a4b1ee262cb4898b29e24012acd096b3bd2c5b89091efbe2e535c97b2f354d7c89535f1a67fb89d 0x8fd6af4248abd0048e692dab898f6d5e62db3898b6d2253c486900d1ead3d4b6953161a52c7b684f2ada22cb47900af3bc02bcdf8acd9ea4f57cd4b11da0247abd4611cd90847134b12ce20b513882d45200235ef08d73793d486953aae762e57bd5b9ea753e7a4d 0x4b976ae2d54898b55e322b74894acd6291a236946c8d14567adf8ff6af80123ad8f551e801267a8bb56ae1d267a00ab7bd2cab344b2ade22ed47b8b692262da34597f59e823467a00eb7bd3d5a7b0d19ebe3f567a4ed1da62e58ab93962714cab8900aaf7c2345af 0x8fd52ae2a74894f56918014abf936da311b256815e33bd0a3468092af7c034abd536ae314dab894acd5e801279a15e73be2d578953aada63fe5bc8b8d6f22d55ab00d6afe5fdabd67efb78346abe08eb7be2ed3ab4688d9e7fa9de82e8d5e2d547a8b54d1d2d4a89 0x9226b42357ad11e26b43489ad8f555e92d7b468ad51a92d7b494b5eda54d8b698fd5eb10a341608d1f350a24168b4dead073524 0 0 0) z z z z z z)
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x1267245b8abd49bc579b257a567b268a2568abde12564589238969cd468a0245bdef4578456823469abd235b7bde234967bc235625ab7abd356735ab49cd78bc49ac157b57bc568b5bcd12468acd01250135578b67ab357a256757be1234568a7bcd125734892358357b9acd2489bcde235734691245123557bd257b246957ab 0x13577bcfbcdf267a248a15ab128a467a47ab59ab67de357d67bd123668bc368aacde5acd8ade358b257d58ab24680235123701677acd348a7abe358a57ad127bacef1356234a23695bde57ef235d37ab27ab235a68ac249a0567125b1289057b1567014549ad8bcd356857bf2578346801234567349a157a5abd57ac57decdef 0x7bdf3478124725bd89bd2348234c49ae49bd2459137b367babcd56783467abcf58ac0257489c4abd01348bcf57df02674579235e57cd2347457b357857ae17ab4569245d235949ab589b247b12390234237b2467349c24790346015b258a68cd23671269469b489b02567cde27bc345b5689347b178b9ade9cde68ab249c8ace 0x37bcbcef14895bcf9bef245e238a4bcd478c167a167b37de236a12688abe9bcd9bde4acd567d68de58cd0124017b1bcd0568489a2368268b248b024667be58bd67cd259a2589234578cd359b39ad39ac78ab89ab5abf015a567a346c489d67ac245a347a9ace67df268958bc259b236b79ab258b378b237d89cd39cd125a0258 0x369c12ab013636be126b67bf2bcd9cef489e469d6ade1389adef9abe03681469123d9aef356989ac789d789c457a245723bc157835bd235c568c578c57ce67cf689f5def1278478a68bd5ade68ad69bc367a247815681367267b34ab269c23781238125912498bce01570127468b349b469a69ab8bde3bcd26784689357c368b 0x134a56ab256a158a5abc126a459c2abd78de016b123b27bd3abd56bd2456013b259d35bf46bd367d458b8acf468cabef0126359a3459237e9abc8abc7abc689c5679457c368936780367256b25697cefabdf168c26bc25bc57cf89ad257c459d689d9bcf234b9cdf25de37bf6bef567e236d05ab5abe48bd5bef25ad124a469c 0x289e1248289a348c24bc69ae34ac479a38bc136937bd046927de239b135d1346246b678c236e59bd358978ac789b589a579a578a57894678269a89bc236c0349157c689e78bd356b057c78ad346b35bc9adf125d247a0578125823be47ac23ab1358278a267e37ef13ab3bde123a45ab378a9def246c67ad6abd67ef6bde7ade 0x345d345a3457167813450678239a137c23cd037c29ad459a567c38ad48ad47bc79bc7acf127a3def57af3456037b057a238b47be078b367e035607ab9acf56de59be679c357e48ab178a45bc034579bd14575bdf135a456c58ad6acd356a479c479d79ac4679345839bc24ab0146035b015648ac456b26bd3abc278b245c027b) (l 0x256c678d246a239c68af6abf46bc79cd6bcd389c26ab39bd146756bc368c168b9bce59ad156d479b35ac567f23bd36bc023656cd47cd7def568f58bf013727cd68ce269e279e249e279c38ab257978be28bc248c289c8aef249b0259348b69bd148b013912790357138b157d046748bc459b0237abce678b678a569a4abc457d 0x168a147a279d59ef28ab23de2ade59de69ac28ac38ac8cde478b146d67ae37ae59af025a012b78ae35be36ab07bc279a1348357938cd026b038b148a369a26de138a025b357f27ad257e37be156a48cd0358468d268d278d59bf79af345c358c37ad589c6abe01ab46ab16ab46ac7bef36de56ad35cd458c135b29bc689b5adf 0x79ad13471468 0 0 0 0 0) z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x679a, 0x689a, 0x789a]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 4 5 7) true) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
  bindOpt (addLit s (tri 10 11 12) true) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 9 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 8 9 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 10 11 12 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x4608890a0d89b737284df4060 0x10a9c7ad9 0x10a96c236 0x532373bb17db40ea0042d40a83d70aa355d060 0x42a71e60410967 0xf7899552dd0c8b8b 0x46e605b685d 0x11b98100606cc1b75) (l 0x222a37302aa630061 0x8dcc083d17810819861 0x183d1780d43006f 0x1b971eb611b9810425980183b07acce3094331ae194189b 0x42a71e60410803 0x14ce3d1b98119c2640981505f185c3034 0xdca370041bc9b01505e5041a85e 0x237302054c1b75) (l 0xa671f1151b981042598673331780244280701f185c3183 0xdca3709a89db68cd 0x14ce3d1b9810c600e30956012ccd41895 0x42a46e604102aa004d915d460 0x42a46e6040a0630041496446127e50d5909b 0x10a9c7981 0x472ab4727b8f82bc 0x10a9c78028c2798f804731c2481a80f) (l 0x7638d57a0243198f 0x1c68ce57315428971 0x6e622980004b44cc9ef 0x4024a00ae 0x6e5c7c4546e508760c644e8cc012ab472e34cf84733266cce8bd01218d5e88a 0x119a390eee354f870336c085a8fd0360ae2a9e6 0x1b95b03487623371a2ec5eb8903667430863012a4cbaa393d414db7c55 0x10a9c7802) (l 0x10a9c7a38 0xdc9800066745a062 0x21538f13667dc681b 0x10a9c78610a6310ce9ef 0x6e476003472e345d853188674f5020 0xa071e3411cb8d116640f718f 0x21538f136e343088b0862ec6219d 0x2151800c2a3a2fad0) (l 0x854e3c4dabe0a63111d8855a27b8c71e9 0xd78033200f80a096 0xdcb8f88a8dd5d9421d831801a3908e67430852 0x1b971f114a10ec44e00d1c84733a18429b8d2f8b44cd945 0x48866 0xf013 0x49868 0x10015) (l 0x13015 0x13021 0x30826 0x30858 0x4a86a 0x738cc 0x8a0cd 0x9f0cd) (l 0x3185a 0x8790c 0xb495e 0xb4966 0x12da58 0x4b86c 0x5186c 0x67896))
(n (l 0x74896 0x748ce 0x37847 0x38847 0x3806f 0x5208f 0x5308f 0x530a5) (l 0x6e0c7 0x6f0c7 0x9210f 0x9310f 0xbf169 0xc0169 0xc017f 0xf61d7) (l 0x13925b 0x4c86e 0x52898 0x68898 0x75898 0x758d0 0xa10d1 0x10e9ae) (l 0x4d870 0x53870 0x5389a 0x6f8d2 0x7689a 0x768d2 0x8d0d3 0x6f0a7) (l 0x760a7 0x930a7 0x9a127 0x930df 0x9a0ed 0x9b129 0xc8183 0x1071ff) (l 0x1091ff 0x10920f 0x14b283 0x14b293 0x19932f 0x1f43e5 0xdc9a0 0xdc9b2) (l 0xd1992 0xd2992 0x108a00 0x109a00 0x14ba84 0xda992 0xdb9b4 0x112a22) (l 0x154aa6 0xdc9b4 0x11b9b4 0x11ba22 0xdb9a4 0xdc9b6 0x112a12 0x1129b6))
(n (l 0x11c9b6 0x11ca24 0x1139b8 0x11d9b8 0x11da26 0x16c2d7 0x1ba373 0xc04815) (l 0x11c09805 0x1840c8df 0x5385d 0xdc89d 0x27509ad5 0x6dc4eac1 0x2756ba25 0x11c04815) (l 0x2487815 0x5a404815 0x240aa5b 0x240aaf7 0x240abad 0x1840d8df 0x6c7688b 0x5084d) (l 0x6e4268d9 0x11c09a67 0x5385f 0xdc89f 0x84d6a89f 0x6dd6089f 0x8956b89f 0x11c0a975) (l 0x11c0aa67 0x11c0ab03 0x11c0abb9 0x6c40a90f 0x5a5a9815 0x5a40ac09 0x55c0a5b 0x561ba5b) (l 0x5628af7 0x6e41a8cf 0x51853 0x6e41d8d1 0x52859 0x6e42c8dd 0x6e4418eb 0x53861) (l 0x6e4308df 0x6e4458ed 0xdc8a1 0x28509ad5 0x2856ba25 0x6c56090f 0x6c5ae90f 0xb6519969) (l 0x1185c0a5b 0x6e46883d 0x5285b 0x6e46e85b 0x6e475885 0x53863 0x6e46f863 0x6e47688d))
(n (l 0xdc8a3 0xb55098a3 0x6dd608a3 0xdc8a5 0xdc8a7 0x1138a7 0x1558a7 0x6955f8a7) (l 0x695ad8a7 0xb55098a7 0xa5dc48a7 0x6dd608a7 0x6ddae8a7 0x104cdb8a7 0xb5d128a7 0xe2d548a7) (l 0x1609b9 0x1ae9b9 0x2099b9 0x16ba27 0x1c5aab 0x6956ca3b 0x10acd2a3b 0x695c6abf) (l 0xe3d09ad5 0xa5e30b89 0x6ddc6ac1 0xe3d12ad7 0xe2d54c61 0x80d011 0xc3b866 0x1983e807) (l 0xc57890 0x1a00487d 0x20c3400f 0x1a00d88b 0x1a042813 0x2340f868 0x2ec3400f 0x2ec4900f) (l 0x686590a 0x480260cb 0x1a842815 0x843508d 0x2505e815 0x50820cd 0x806690c 0x14866922) (l 0x43866826 0x49066858 0x49073858 0x4c8410cd 0x498300cd 0x2d5049aa 0xecf09aa 0x4906785a) (l 0x4907485a 0x4c867884 0x498310cf 0x498310e9 0x4d0460cf 0x2f5059ac 0x4988d847 0x4984c937))
(n (l 0x68926 0x75926 0x23868934 0x600c8899 0x68468980 0x6cc8c980 0x69475980 0x6dc99980) (l 0x6e4a1980 0x7b8ff899 0x83c689ee 0x83c689ae 0x9c84ca83 0x9c8b9ab9 0x9c8f0acf 0xaa499a72) (l 0x9c95e98d 0x50d55a72 0x675392bf 0xb5505a72 0x6bd60a72 0xb5d0ea72 0xb6518a72 0xa858738b) (l 0xdc992 0xdc9a4 0x89cc8238 0xaacc82bc 0xaacff2d2 0xb6155a34 0xe31a3ab8 0x1099b4) (l 0xb594ba22 0xb614ba36 0xccdb9222 0xe2999aa6 0x8d999b74 0xccd5d38c 0xccdc72d0 0x10a9f4a36) (l 0xfa5ab45c 0x1111f4ad0 0xfa62f36c 0xfa630384 0xb6155a38 0xe315e347 0xd1dc72d2 0x10a9fea38) (l 0xff630386 0x540b007 0x6009805 0x11c0882a 0x5a4a6011 0x11c0982e 0x5a409950 0x3f0308df) (l 0x508fc 0x4281a8cf 0x4281d8d1 0x4282c8dd 0x428418eb 0x5090a 0x4801a8cf 0x480458ed))
(n (l 0x6e466956 0x6e466964 0x69450964 0x6e46697a 0x6e47397a 0x54b49aa 0x55161d7 0x28509a2c) (l 0x2884d847 0x4306883d 0x4306e85b 0x43075885 0x5190c 0x4887688d 0x6e4b30cf 0x69451966) (l 0x6e4b30e9 0x6e46797c 0x6e47497c 0x84c51a2e 0x5290e 0x6e4b40d1 0x69452968 0x6e4b40eb) (l 0x6e4bf0d1 0x6e4bf0eb 0x6e469980 0x69453980 0x6e476980 0x6e46998e 0x694539b0 0x84c53a1e) (l 0x84c53a32 0xa5c53aa2 0xaac69ab6 0xa5c53ab6 0xccc53b80 0x113a36 0x6955faa6 0x84d6aaa6) (l 0x155aba 0x84d5d2d5 0xae96ba25 0x155ad0 0x84db8b56 0xd594bb89 0x895b9b56 0xd59c5aa9) (l 0x1a3b84 0x84db8b84 0x895b9b84 0x1fec3a 0x1fec54 0x84e2a427 0x115214a25 0x13800ccfb8d186af43582f) (l 0x372aeca100346a2ecce85371adb551c5557a0b84b820 0x21538f 0x10a807a377f83a81d981 0x1ff5a634003899 0x10a8049ff01e8dd69981 0xffad31a50ec3189b 0x10a826c61106509a2a38 0x42a09a06e30a373040bd19b453205091a8bb))
(n (l 0x42a8c28cd1a80f01ae144da72 0x10a81aa36 0x1b90045e85e01a 0x215002 0x8551840da370922f519809 0x42a1148dc5e063 0x215237178188a186015c26c378d0 0x85418031180) (l 0x8548dc300621362b8c1143 0x42a 0x8c2278a100932083d5bad91762f43199d4dca08c6233 0x11856009e28434804a0f718e385d9032ea18c5a4424dca0919164 0x13c0255e8bd0c710cce821 0x46146e1840d82f004b00d09b334a6dc4e09e284348760cc0a233804899 0x8c20bc4a8021382786923a33e0244c38c35e9d1c298e17a05031821 0x46146e09c178950042704f14219c02441b8c56e6415ca724dcb64c521d17a0802299d) (l 0x11b81b138278a10d24740241eb8c4e4b64c70bc 0x46146e1840d82f12a008dc809 0x461718008309b90120bd1b899 0x3268dcc82d941ee3505461 0xdc8d28c2e316ca373205090e99d00460007009 0x2886946170a2244da6f 0x6e4694615b2600a119071ce30010950c2038ce809 0x37234a30ad931c2b8c8002) (l 0x1b91a4b64c70ae32000cce809 0x1b91a51856c98e15c640ce8bd 0x372348c70ae32000c04b46 0x37234a30ad931c2b8c8009 0x37234a30ad931c2b8c8042 0x5346100610dc2a73 0x37234a3098e00610c5aab970aafc1089b 0x6e4694615b263857190) (l 0x372b64c71af0121f4c80ae 0xdcad931c6740487d3201844ac61 0x1b95b2638ce8090fa64230861 0x3728dcce8083202bc198bd 0x3728dc3e008 0x372b64c719d 0x18f4e89c8c8abd 0x8c2b64ce8090046e43ea37) (l 0xdca378769cc4405f 0x46133a6e4d6c3b4e6221c60420880f82f180 0x2d9372638a290335e00c21809 0x6e4c72cb554e0d4017c084050049cb 0x1b931cb2d5538300610c221cd 0x5b26e4c702e03a07ce608d 0x5b26e4c7346 0x372af5c51ae) (l 0x16c9b931c0083808b 0x6e55e8d23388dccfb8500426c45c61 0x6e51b8bb1065140f00f 0x372af4a10d2338e38cfb850060384d99035e328468af 0xb64dc98e 0xdc8ae3208dc2f002 0x5b26e4c823971800c9f84d 0x16c9b915d184c8239) (l 0x2d93731849b22612a264011810c20240a02f2aaccca1863 0xdc8990c20240a062 0x372008308d1 0x9e8c28980117916a0455d38d5a8aa49938e 0xb64dcc613044d91309712a2649f80264e6042f861 0x1398157603428863 0x372264c085f0680e807abb 0x6e63093612a264c085f0c0025c6a242320341783d))
(n (l 0xdcc6126c2544c80230217c3003471a8908c8d0 0xa68c217dc69272ceac803aa7 0x9cc080d0a218cbec0d 0x5b26e4574613200091b05f 0x37225c4c80307650c932bb 0x2823093613200cbd81a54ee349a839 0x1b98c24d84c80307682cc0aa771a8908c83d 0x14d18441981034e35122b626a05c09aa9) (l 0x373184c113612e2640183b5ae82ca1926 0xdc89713200c1d927 0x11840186171e8a0bd84d 0xb64dcc613208984b8993fc00c1703b 0x6e44b89927e00c1d40d 0x6e63098226c25c4c8030750316b8d0 0x3731849400371cb44688630123f14b861 0x23083c2d207dc6ab1) (l 0x37318494003818e39688d121c2f158061 0x2d93722ba30990 0xb64dc99113225c01237 0x5b26e6308993020091303b2af0315d014 0x6e49384400e59caa94c 0x16cc6130206dc7861 0x230981036ccd6baa726c5a042061 0x534611326051b0151a00bd6b93601201d5e05e) (l 0x29801ad724e4d4b2a25 0x30785a4abab7 0xdc9b18c2264c09ad007031c70d1250dcd68861 0x1b98c200e0638e1a255c944292150215d009 0x1b9363184d6803818b5c688952ae4dd5d009 0x30785a4abc09 0xb6500c61132258b438f 0x2d9373184c889912c0089f968) (l 0x2d93722ba30899 0xdcc6118c8dc011800c260804a73 0x2d93726450e8022f46004b38c56e9c93609b 0x63e309910ee9c8c4abd 0xb64dc8ae8c25a113802 0x5b26e4c889846e00cc00210c2b341aa6728b16e2fa33 0xb64dc8ae8c25a1139800c608533b46 0xdc98003689d33ad915d18431821) (l 0xdc98020b1805a062 0x1b930026d13ad9 0xdc98013689c01461 0x3726004da27005155688990120f4ba051 0x1b930026d13802 0xdc98044c06404a39 0xdc9800040245e98e 0x2791bad903663c0c88b) (l 0x6745d863012e355bc61 0x1b946e348bd2130760bc4da0f5264d9052d702818c04abc8c0e25c3895 0xdc80233a2ecc0046 0x1b918c8dd5d82f0e064630895 0x1b90046745d9800131853a982 0x3723191b9682843b03b87001218cc7abc44ad1555b8c 0x1b90046745d980 0x6dcce9818c28dca1021130038c8809) (l 0x5801363097b414dcd6aa13 0xdc84d17660630a260125ec5e942 0x6e4011818c2898048142fa55c1d899 0xdc80217660630a3602a084a18135ae26105b8c 0x2ecc0c6128606dc5926 0x1b90046745dc61 0x6e4011818c0024a10830422611b38e 0x3720ec10212)))
open T8 in private def ml1 : T8 := (n
(n (l 0xdc84d1766063000917a50c1e821 0x6e40497d0768b81eb8b040435c7899 0x6e4010bb303180048bd2860804c2d6 0xa93526e8c91a225 0xda9815aee3c0d861 0x38f3de044f8ad1 0x372008ce8bb 0x1b90046756cc6110a1ac4da27) (l 0x1b901e26cc0809076aec4b937 0x6e40789b44cb5cc0809718260c885f0a2e1169897 0x6e40789b084898a1ad7028025c60980be145c22d3 0x1b95b289c1e899 0x372008ceb8e8c2215c6227 0x6e513b8e02860407002 0x1b944ee380a09b 0x6e513b8e0286000138c) (l 0x372009c600e 0x372009c638e 0x204233 0x211237 0x222c42 0x22fc5c 0xca8a2d 0x5cb1a33) (l 0x8dcbc849 0x64b2a33 0x74b3a33 0x8dcc085d 0x8dcc1867 0x24aba2f 0x6cb2a33 0x1351b97b) (l 0x7cb3a33 0x8dc2897d 0x8dcc085f 0x8dc34983 0x8519967 0x8dc2997d 0x10cbaa35 0x8dcc0861) (l 0x63d1c88b 0x8dc35983 0x254c8a39 0x119969 0x8dcc0863 0x63d1c88d 0x8dc36983 0x8dc38983) (l 0x26d1c991 0x64d1c8a7 0xd2a3b 0x8de30384 0x11811cb86 0x8de2617d 0x8dcbfbac 0x8dcc0bb8) (l 0x63ddc239 0x63d1cbc4 0x8dcc0c08 0x8dcc0c1e 0x8dcc0c36 0x8dcc0c50 0x63d1cc50 0x8de1c183))
(n (l 0x8de29183 0x64e1d239 0x64e2a239 0x6e40138c 0x3720091380e 0x37200913b8e 0x84308cf3706d4c0abb 0x206a0686781f302e356a38e) (l 0x890ad9426a5dc7c61 0x20102380d05f13633c76181 0x21168042f8cf370aa8909ab1da07cc0b8f 0x2242b5d09126 0x20100682d85f19e77c76a36 0x40204701a0b617c4d832 0x202a04067212 0x20100ec0d05b0be26c198ed) (l 0x20102384586102010cb285b0be26c19a1352efa44498119c685c6b8e 0x2189b71e88c4c2d7 0x20100380d05f0e226c44981 0x1508664c4dabb07ab65c6c61 0x202a0582189b4268e81e9a171ce30dc460 0x4332626d1bb754db1844c04d 0x43351b9b9 0xa88e1161351315110aaea062d471aa9d11b8e) (l 0xbc35a3744cdd512a75 0x1511c0600d98171e0bd1b09a 0x5447018036605c7a362ea0410985f 0x2a0ec4701802c06cc0b8f05e8d808213 0x2a0600da381360445003d 0x2a20c47018036605c7a361360450985f 0xa8a207620c4701802c06cc0b8f46c26c08a13 0x30605c7a37) (l 0xa8bb11c0600d98171c8990994310a1344c061 0x151762380c01b302e3817a3602084ca183d 0x1d818036b5d098d1 0xa88e03006cc0ad7470044da83d 0xa83b17620c47018036605c702f0728d808a13 0x47180130608dba24 0x807227 0x4701b46ee3c45ad9) (l 0x8072d8 0x6d1b86171c83c69c60 0x2a2d45d88e44c0600da37576184d8b8e020894179b8 0x545d88e44c0600da371406c56b81105edd4ce83d 0x2a0ec5d88e44c0600d98071c044179b8 0x19302e3c93861 0xa8b5076239132d903206cc0b8f0200bc1c9b8 0xc81b302e3d6b861) (l 0x10151762396c819302e3cdc2aa05eb596a061 0xb640c81b71e6c50f90b 0x2d971e0bcf7be90dc60c0b86b 0x40545dad9036e3d1b1b805e18111098 0x216a2ec41a26032605c71b80c20444ca13 0x15036605c72d737018008098 0x2a2d40c81b5ae6e09382f0dc6d5689b18c2824f790b 0x10b51766056b9b80c00444c06e8c28250f86b) (l 0x2d724e04c94a23 0xc81b3706c5a990b 0x20c93a135aa13499b8d 0x2a7145a8bb11cb640c81b3006e0ce8985aee3817c60 0xb5036aec309b35ae0be30a0943e1ac9ab8d 0x8980ca376ea18512a73 0x640dabb3626e23090b 0xb532606cc01b833a26cc803c36eb5dc7460))
(n (l 0x80400e 0xa8b501e6e0c01791400ecce899 0x6430aba3520f1c7460 0x6430aba3520f230a12 0x1a9b8032181c7ad5 0x79b81762cc4c86024ee3808ad4 0x350366e0c081912e29e30abb 0x540db8e1a241453a13) (l 0x1b821229d00b8f 0x4020dc0bb 0x1008370185c7980 0x5a81b3701840cad746eaec179b38c28250f846 0xd9b80c2b5cc00985aa6089aac0 0xa8b501e04c3081971cb5cc0898 0xd861416e391bc60 0x150368983081871c6051c098) (l 0x4020dc061 0x93980 0x1275ae0bc371b5307185c686b 0x350366e030181032aee30897 0x2d41a80f2821804c9b50bc9697b1686e71816aa13 0x4020dc2d70322651b46136a83d04abb 0x4e03c4cc6121ce3426a8124225808969 0xa8b506a03ca0ad90c0e3e30ad4) (l 0x2701e804c889988ac3e2e2d3 0x9c07ad924f1816a0963224dc4ca08 0x403c5204c 0x2d924ee3d6a0964467bc4c85f 0x8041b8 0x540d9b95b28980c980 0x80438e 0x1008033180c02d9) (l 0x1008 0x902ab048d83d 0x12064309b846e0541eac1 0x251b8ea2486c41dac101e4ccc886322e26c8da73 0x904edd56b9801d40504c46158203d059b6 0x50cd88148c2b040789e3664d9c291a20a40c0b096 0x1b0466e0c02138c2429608bb0da45c3589a 0x120640d8613708dd09c612142ec31a73) (l 0x9c701904e6e0751260282623090a71ae14be2c02f05d89119123c4a1181b6 0x14c50d6b98002821630b855785e0bb27232289407862 0x24a19455ae05230b8d70a5e0bb18231e64482a2526803c31896 0x126c509ad51d818dc69b6 0x240d861370b5cc00985aa2f560021 0x1393f286b5dc289e1382f44b80d15e1182891a 0x25b209c9f9435ae67d1b83b5aae15050a213c271390bd3660804680f12e4d09b0ba 0x96c81b0c26e16b98002826630ac0) (l 0x680995aa9c81008c 0x96c94346e3404c86326cb55658bd71672ce6821 0x138e032184dc180 0x907a4dc8f015 0x481b04e6051b1351d40ecc893724ce295c2ae244a05419284e44784280f 0x24471b971a898a2ad7131184c8980 0x4b64dcb758c0b2cc00ec20a2285d983 0x256c819036184dcb8d44c2656a980) (l 0x4e380c861 0x42989313f01eb553f05e 0x90c0260139b101f18160abd61ebfc4689a 0xc06c4d980f8c208160a72 0x4c18136e29a30a2446c03c428624e42f00389b 0x481b0c0260c09b336e299c6ad78c28d90594301ea3c0a062 0x240c8601d40ed9988e36aa14c09b336e299c6ad78c24dc07863 0x98303185c6a2446c0500786214c49d4785f44401c1989b))
(n (l 0x262309378241155909b 0x2266eb1849382100e88d19a59 0x4e380c898 0x1816a8a616833941006 0x3c0b6144929b5 0xa302d559e604cf8a607816c078d13c234c2f1b9 0x213318169acf5966040a0a7362849c6821 0x2300a73624354281f) (l 0x1b171a254102c1 0x4e380cc60 0x90c02663098005e6e160862 0x380b45fcb00070ee4dc97924 0x4c80f5820506885b426e2a2f2584b49508a894 0x98c26041081701e6e1608140b649db89fe1d23ac669b5 0x120663098140209c1081701eb04d285b0dadc6139fe1d21acda2b71b87ecfeabb 0x4610bc29c0a10c00e03d69ab6) (l 0x133184311b157cb049b9190b61340783d 0x9c7019 0x24311b10de0d06883b 0xc01b31e0bcc8978 0x25c70180c4e36308a6 0x71b1845390f 0x1858206c4d91a 0x9c7062) (l 0x9c738d 0x30b06309b10366cc34a72 0x138e 0x406c4c38d0c4084c08a601e4985e2d7 0xecc09b901e50c38a37 0x84c021302e2c078ce3231144da3610a01d12982 0x9402084c08a214c03c674450e28e16ca3410a01cc1b57 0x244c0217166dc079275ac26d6c967) (l 0x4c38b36e4d44d841 0x51804c021302e2d6ca2324e2f51205f 0x11b50424316c8bb17ab5d1120b 0x28c006c4c062 0x9861cf10d89916207ea22b5d 0x28c006c4c021 0x28c006c4c180 0x4239009b50c6234370333066ccdb2d7) (l 0x406c4c063040605c580f 0x91d2d4176b5dae45c 0xa3001b130b584d926 0x51800d898 0x38f2d00f1ae2d5 0xdaa2221803cb329642658905814 0xe3cc086307403dae2d5 0x8daad914c0e89392303c84c4a8d0) (l 0x236eb5813990264340470633dc8e0be1782ec2281d38b8aac391945d 0x498146c055abc5d 0x84c9815b3114a093f716804078a61a04d86701544a0bc421b9 0x91326dcc08604708d8530ce02a0bcdc357 0x8c0b586885b6aca98ea297 0x22601e49cf7c086a416d5322a3a8e1d3fa23 0x109936eb596ca3671603c1383c14416c99968 0x12264c0ad80740f1550d0) (l 0x51800d9b7 0x49274446d40ab5d 0x80d89936cb5c6800f 0x71e06c93861 0x8379b624eb5c5202701e344b4094 0x1c7c6036c49d6b86211c0f06885b00e6d48605f 0x146003609c1080f1a25a04a8140b66d441232 0x449dc69a334a804108073683b5ae85f))
(n (l 0x138d46c0840785b368d740b90c 0x38f370b5c5390f 0x11b624f1156a0a404203c68b5d1045a0fd814 0xa3001b 0x20346444aa37 0xe3c3085f5b26d511927 0x1460 0x4b643181f) (l 0x12d65b02e8c7980 0x1098 0x96c926 0x12d937009c0782102816cfdc09 0x449e09863 0x2 0x16a83b70a1c50580f 0x210126015e991) (l 0x5b31816a8980129617a07130220d05a37 0x1938c0dd55db85036604370840269fd3a883 0x5b249a302d71302801081a17a18cdc38c 0x36222dc6ac1 0x1b1596084e6c0d7171548584d 0x5b223a302cb28a2605002139a18cc01b919d0a421982 0x1e81a17806019842 0x367035c58438aa1108a84d) (l 0x111ad71302804e021367034a0a0811604c08b8b087154db89b 0x3854e61b40d89a 0x1938c0b544c0634160244181b 0x3262611ba6f616b944a809 0x2991ba6f616b9445809 0x2d924cb556b89870a080c020a1162ec23809 0x24c26410809 0x932d713206846a12) (l 0x5b249a3038e 0x191042600bb009 0x27076644bb00f 0xb6493460130084c001b 0x2d924ce3cbb08336c1ac23884 0x644bb04508e07c5e02e 0xb65c7898322605c586088a2f004af475459912982 0x4c38b1366dcc183f) (l 0x11144218d107171b7af2 0x24c180311b6 0x2d924d1804c021 0xc88202ec10c3681b 0x5b249a30098 0x12612e08404060 0x4984c9322f827010224 0x5b249a30180) (l 0x9338f13260410ad7 0x2d924d18010860 0x16c9268c00844b862 0xb6493460 0x23a3098071c260dbb8b 0x118410b850b8b04d5809 0x93461130084301b81789cc38990 0x16c926370644d7a39) (l 0xb649306226064404239 0x23086132263d5e81b 0x6c63082114027031b852686296091a206414428bc 0x93461300260309b73726bcc784508e64404062 0x2d924c60030a276e4db55e38c 0x8c21853a81b 0x2d924c6004c021 0x2d924c6004c060))
(n (l 0x24d1844cac10424c1c2860 0xb6493180 0x100a736eaaf40d8842c86362f883 0x2bb03e2f00a8a0098114c1885 0x1910129604dabd 0xc0abb012ea91b443 0x94b026d699ff 0x14d1853999157a8e038b85) (l 0x1261068900a860 0x298750273020ec1eabb06aaf169c5f178055ba860 0x270766dc9b80f 0xea3020f55d9b90c407c0413526e0cc308bc 0xb649338c 0xa68c26040ab8f4648a041860 0x16c926 0x5b2262300215ae1800db8c) (l 0x9b85c2c8608979b7 0x2d91304ddc5b8f0125983885d 0x2d91311800d9915a8888298710b86d85e964 0x1c26e26cb21b7 0xb644c460 0x49c4c06003609d132234e61709416407cb4c532bb718021120bc 0x49c0da264468cdbaa57 0x49c4c4610e218911009) (l 0x16c898 0xb542e0a607896891009 0x4cc6071c1802e25614c490040841d41f44ab8c 0x622408383481c 0x2d95aa8d8531b55765a004862 0x1818c0b3d1101b14809cef8cd02a784299b558017065964 0x93c6071c8d80dc273be054f0925582e342c964 0x5a60685384c362255c5b8d41c33434809) (l 0x5b3181c7060 0x5b26945301a01c8496093771a43c109e0 0xb663038e 0xdcb8e 0x4eb60b280f 0x6e630a36 0x6e6308cd 0xdcc61) (l 0xdc980 0xdca39 0xdc898 0x6e43083d 0x6d54aad635b0fcf788c24e55db9863 0x6e430ad8 0x6e430a96 0x1b9) (l 0x227 0x23b 0x2d8 0x374 0x1a2 0x1a4 0x126 0x98) (l 0x192 0x180 0x6e 0x70 0x47 0x1c78d141e3340d83d 0x38f03e0f0b4a2d 0x1b519a0257a35d))
(n (l 0xa636a32d4b9331d4e24b245d 0x2736ad751100f 0x1b56ba08466809 0xa66bb1746f863 0x1c78a404e6d0d8a11 0xaa9c78a6 0xa76ba49500015 0xa76ba8000a03c) (l 0xa42480544b858 0x71e29d6a4510281d8bf0d1 0x15538f 0x46136a4955b859 0x1184531b53fe1ac92ab7 0x1c70a65a87fc35a22 0x1ff26e1708a80e4ac7b00aac1 0x71c2996a2d2) (l 0x8c229909b8d448038310d0 0x2308a641e6d568b8d44888807924 0x20f0b80e911124 0x14c6d560925 0x46114883d60abb0420f03b16824888c07bac4b42082c1b7 0x71c299ae2d4 0x14c6d50903c02aac14b883 0x554299a31b50b67f80738d4245a41e021) (l 0x8c2e35b8863012a554f957 0x554298922d301c8480ab89 0x2aa14c4902dad301c171602122d04cc04062 0x230b8d1ce0254b821 0x805ae222248b4c072c103683842213 0xdac4202adc475c5f 0x2308a636ae35592b652aa5d09009 0x46114c495091b5) (l 0x1250d64a5082c18860f02c9b1 0xa624a1ac94a10582e3221859 0x71c299ae124446b4d60a13 0x8c2299aea13 0x461402d7569ac0 0x8c209d69ac103605475b8d 0x461148d75b89fe126b052b0cf02a4ddc61a11044297900e 0x4ed7407c5d) (l 0x230ac101eeb151b8b 0x299aeb710d61b5608140b2e315f45f 0x2308a66bab04300140b23355338c 0x11845335d5a695c0a9b4 0x11845335d58295c0a060 0x2308a66bab0430809 0x1550a6 0x554d740481a) (l 0x554d7500b8d 0x5546d804ac152eccd2b212 0x15535d 0x2aa26e7f804b7112224d60a57 0xaa90712358295900b6f 0x155137126e352bab7 0x2aa5a61480eab6 0xaa82dad3078288262b6) (l 0xaa89b9fe05c4342610b 0x5544dc2d9ae 0x1551370b6b0407893 0x554164da925 0x2aa26e16dc6893206cc873a97 0x3c13a5b 0x3c13bad 0x17007859))
(n (l 0x1185c6abb 0x16038c 0xa809 0x1703582f 0x1185c5aa7 0x8c137 0x644b303d 0x11baba) (l 0x252c821 0x17004853 0x5802697b 0x2aa 0x2a6 0x2a8 0xa7 0x2c0) (l 0x2d6 0x2d2 0x26 0x38f 0x460 0xda85d 0xda861 0xda863) (l 0x3103d 0x12b25b 0xda925 0xd7430809 0x14 0x12d9b4 0x1b4 0x5d) (l 0x125 0x61 0x85 0x212 0x35d 0x223 0 0) z z z))
open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 11; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n
(n (l 0xdabc0b9b4188f33dbf1ac32495761200f58ac04976ec042e5c93abf07205c9ac140fcdd62635718478160a474601171e17f77198c7cddfb7e0b4f818a0f365b5cf960108ec04ac382d18f1385b4c5ffb1885c588ed834170e7ab05f60b6d7036c0f8b80ba08c003c1f785c1bab5d52f8cb6781f5bd40080c527c17f71d77198c 0xc4c5c3c101c5c2c1a2819d6a06001020185dd8bc5ed1720bb70bb357c2f114c360230ba001e486cb838b81bd458a81ff8b7f8000080180fec5becc722ed07dbb110baf5868b7b85d58b798b778b758d7d96e70bfb23f7d62b010ba70ba325fbe0b01f66313e066a0416e303f7190560cb1207b024c3dd8b9f16df7accf83f0b6 0xe6a114058ca084c48390bbf0d885df5d117be88179e17961036450d9d8c62f1c15000097e29974f174b17470dab4275e8205ae33192165d0dea000f2f504017860d53708390bbf0d8a2f75d1a13af4102c000b9f8b9d8b3f3e9d722e6e08cb9983fd972f5466c6cb958b938b918b8f8b8d8b8b8b3d017f1d31ad024229f20d45 0x3b4a54c40d1250a33d10c8ab29099ec821bd68c1c1474835068a06041b1500600102f7230bb0bad8bab8355082082e6e01a24a1466c8250837ad1801988c7a1b106297445ee5d4c040a817ca105310dad8260200668c1bd054001ea04bf17a6ec10dcac94306fdc590a0f4104d39c75d8eac65040200bc306a9b87b883d040f4 0xec97629401808431b5178d0811963e2fbd66a17d617ced09043dc041342a85f1a14403fce7662b2d3268aa7668bc1808baf92d4a006d4109c2f8c090f771a82f7da012c4e1ac616b81cb00e2f84230c7be4b18b6e98d693e58a8bd5216dd19240c38ae08764b46762a621f44ad71c84d3a65fa849422820f85ed9d317ae4a90c 0x19a004afb450540009f06b5682f5121625fba64928d8a8729722efe2ef62f85ddc10bc2f9d67aed504370d4087e17fe17010ec090bb98dbdd9e8bb7ace45502158036722ed64b50bf358cbb4436a086e17f608c91df1585ff5961b7e00008ca22f83505fb803a10126020866101da220b17e6085e2ece2f810add9a08262ec6 0x306018c600de38a3e9600740c0b03fb17977728fa0c070acecaa088ec8b9885e4c5e3d0b24c365f7f708160cc568300c022621f44ad71c0bfe621f417b617360b7c22382218162b4010107d09a30d373e2f5c9522f1630976e86238aed9044302c5689521c517870082f06083e84d373e4ff98283146322f722836ab49047d8a 0xfd08ba06ad2b4dd213421818e98ed0e2f45080fbdd92fcd4032092f5ee3ba5ef02258dcdc671d6a12c74cb201fc6ad7425686d5c6213411f62978004d0969a033f405c663080062809fe0b4f835a85d0d42589f006f24b65ea90b54de2f7ed117a70bc7188b4404370bcb17a3179f0242f3636f767a3116881c90c0f254bb843) (l 0x8aa3a62822b82acbd9860b85c190a185f209ac485aa8545a8be27c03091f4edd4784c118e843398b8988aa39a60c0025a0809f1826d081930506293e17aa42e3c2608c74212f5e08a60482a052ba019dc143192e831518ea3e422a3c17e9334c14248bd582278120a574031b319265b6e862a2f90bae6b201050207b4d5a089f 0xa0485f5dde265d18fecba2fa65d85078d41856861135f768be7b32c8afb54240bf50a21519576a2f89f00c247d3b745f2c309c115c356bb04817c717c325284817bf1a586cad64308c5eec116d200380c1f3745d85079869b9f6390240cb1c90288f098231d08673303c1632a8bdb88ac64d8a81836148c3b9880d6fb307fe31 0x617df6a6011b9127bb350c3b0d4186e133e195a100217aa42c2f7b8cc60d6802d8ac7427c1866027c2158239819708d62fb608de185eb6160008d6b21684b25328ad74e2f846742abdc320a0f4bd0375dd20d3c231bbf506ad204b23e1b9b8cc03a206b49f0bd52168dbb745d87d2c0370ef900c0e0117c64a019610fc19bfde 0xc43600661043f2cae5fdde020298102e70846b69267b74c37f1ad5aaa12508ad21dc210811dc5f20209f0bf9acf45fbc622788040384303d6ca2fd6187e186e2f91f3b04372b250c1bc01642f716c283569083d2f40dd7748c0f8cc34f8eb64558e823782295a08d6d18ca236bc003722fceb61127bb21046f59a8bf1861d89 0x5a306c4181d8267848f68c1d8605c66016730261b12e810b6173c64120130a9ea3c540e04bf9897198c091618b618ae74c6298b34f97f3c44603c121c313c312d6e2c0010eccca58decc5e1a09061076e9980b18070c475b6ad8430bd800c01ad74cc2f01784823f823d82318c02f82ffef051945cc3845fec10bd67aed50bef 0xc593ee6123186f6d1b704c0468c1bd05400035af5025f904bd562a90b4082dbd01cd607fba618abf89f12299093e1b1e320b812024d81c097e730631824b862f8c11b441cc1b0317de3a0d578c82e04804fe87a8f69e2a07025fb84fa30765fc4f8e9848b1bbb66502fb6e032ecb31b8124de0a303e3036ee94e7f3032e3ad9a 0x7e18ce0208832aed457028695803e838a307698812bc3961c2b75254932460dc30eedf5310620411018c0b9c066c76f2a380421941c24a95b28c19861f8e2c197008aa3c208c178c15b0018884a04ab3c66fec63f40060e7441e6dd42100604431e42538820100e15b282518197d21dc208ee3c9827194806006ee2780cb591 0x5e7fc41b145ee12ed6aa835790863f863da3a7200d537018ee4484b712bb253699a329033b92b2f3fe40d8a2f79096d20dfd9b429b69436856007e1a21700c00205eec9610cc31cda20c2a10b201063783aedb4611d030cc02cf61813e61246dd763744d3635a3086ecc07d941e31ac12cc412df56f2a3899232d254bb9460a3) (l 0xdc619ac3027e104616c615c650cc508230a6309eb39095eb984ab0708dfd8640cb30961700a043a2023d872460133a40650384053c2440135da5299b517bc2485c04bf0648455ba9b9fd1887043a0c2198639b4418542467a40344c82383631bc37a08f460c87041b0c83150e401aa6e031dc89096e25764a6d3346520677256 0xd3056d20dfd0e424825f832422add4dcfaa8f3998631945cc645838419032c5c028301e83d201a28ce0f4c823836c8a3e8617c37ae39a320d4106c31fc105c12ac320c31ed1d0a87200d51f46e12967d11212dc4aec94da668ca525782390033b551e52c6c4ba22f7efd18e9304daf8a6da50da15801f868a738182e0180040b 0xf084838040025baa13461a6e7c329a28517968e230ed741a649b701abb412a8e197c99877694f291f431d42297c0e69745c29b80d5aa8e1a24a13705d03569823e90c284906ff398d68c0f30e6861186f1f4188624f7dda1b9792843313c2411fc11ec63a300be03846500a7928239bbb461ac619c30043310ca07080a10054d 0x40675d88842da36e8f342326be3092ef500fcc33f8b0b8cc6039b192e192606f60078c5b1f418ae31162ce0c4122da619c4f10fc18871260528e19abbd4cba028132caebf768840ac65d0c8f26487df310602060a098e30feed50f58647459576a2b81434ac04a59848fa04c308408e633500402061ec95a095e66d100b590c1 0x9bec6d5e2208cc5185fdbaf4102cc18e5989f0708653862586e5800c2328cccab71189b69cf11420312e09b664d189379c99d47427300df931eb8eb4db7712189ef350c9b04d7288088c9f188f2200e8326c133c121c33ed934557e885110621c40e02698754c9aa488803a418099e00de62389fc9620ec4cf19b6fd7e620b9f 0x66506a82439b875e86558c59826fbce474032d423781b11862f7f70c5661174011b0e8cea8757a0826786d5a12bac67db26aa3d019d76222abc60187b0462bdee2738ebf3d7e72d611d1061871093e32ec62ac32dc629d6e209b647832ccdc0354362195e1956f70137c9aa9cfce474032f92011b67543a99345578b972e8308 0xc1432ec1af868a730d56003301971d601319684137004b32866386618c63867ddc66301cd8c93155e314dd82b8d0dc8c61865199956e21986d39e22841e82093e16bf70a20600cb75b882262fc24f8cbf2ec6e1083d04127c2d6a221c5a7065fa6218bb45efd16c56136c0e2bafb4432bc62dc9aaf391d00cbc1979b22b002ec 0x18c6f9338eb33918885c043f08bbc00135c6721b1a2024dbe8038709c4bf2383100e38be636de4a0b9840c6b938d98d3089b10f61a2c00135c6721b1a2024dbe8038709c4bfa38173aac8e0c4717c02ccad00b1bf2584d30483083b2f57a8f15039b133d9e4633d7198cd18333d9d7622711c27186e564a1837e8a19961b8a33) (l 0x2b8cc604c706598f727c1d11f4d00750329ceecad395a921a5c7138572a31e60cd7d431de31d6b910cd718e758584eb436a1e4139c334c2986498c5e9ad40091d09f2e33181969ba4d97a4a0c0dc1b0cf2b1035670ed740cc70242e78c824026153d478a81c097ede262370d8c27186e564a1837e8a1996c01e0ab61726370c7 0x8ce7190f7b28774890ea7d4ba11b409fef610c5abaef2122798ae3318cfab9d72809f619c63216191e19be320e09185066d8fc0ecbd74997eb209ee19ae9ccc81a1f57320914a0c7f8279b4a07693b49d23dfc1adfaa86e187ea284867a6715cca1f413cc63ed4a3d14cc34a04ef07693b49d2fb050f87481ed93de0eec394c6 0xe301ee225b664bc13ac39ef91f832561b90da335264ae45edac309a209d610ceaeea437a09cee5839324e32460513998fe9ba0cb0a06368647deb264191b0ac3352648c8b936574a6317b484cf19d68897a68d0510a32264f15801d09f3505c66322ff098e348e8a52cc247d39add2e2382db0c5798b40064a2059d7d992407d 0x9e6091851a2469214fc8856fe697720f1cc3e35f123266473e225ecaba515816b5f89f0d1576abf81fefe1410fb42aec5ea2f8119aa8e05c68175cbdf57f0f4f18861f762260336d3d575a86971c3dbc394c62d417198c025fdd5e9200fc566a8028132c62b8cef078aeb50d2e38322ccbaf7926c93e7ba8c7f133cc15eda082 0x64142d0c067fb94448bea7d292207833d0de9201a2a4afd248e3923b0f10c6b193f104869342be850c3e75ca0c9dad9512268d0ac88d1b802bd395f3210872b501a283c7ca8cf4190abbbd495a38fdca34c251a160ec867dac61a6b333713202838eac9837cf5864dc69a5cc67d8dc0eca644cc3ab3a8f3214224b953c819ee1 0x80b856028b8fc7aeb560d0b013becb3296328ec305606e19430d07048c28d123490a4394adfde0819709ce19b60a161d931ea181a881edb189c0035b4487506230399ebec4e6340d732a50cfafad6944ed2748f7f0885137a299804ef27693a441575c985fcb8cc627cd40143c68a025fea421c6b92b471c32c3c52cf8934287 0xb6926044e4c120735ba7505c66331ac6adb819be3a2095e30d34892627a86899d2ba06adb86a0b8cc61ede9230404c36c773209961a1ea51f5a0a56ba9342bca4655c654c321c21ef4a03fb4ed2748ca7be25ee219c6e50cfa0a4e4cb1d9024cf412ec37a4816aa86d05230cdf050b0ecac65840a3ebc50a7ec578263d051b73 0xcc3e345cbfbeb960d1b196304ce173ae5ec21898debf13641e2fe182893b6d4d588db133f9ac0f76f90b35063592fb1ab6e0699869d201fcc5b368289868b877509294195f33067d69407f69da4e97d80cb9983b219d6ba55e6802656c19afb5131b05f714be1cbc175c98f4170ac41c3f09b2f795ac91b7bc90782b97f097dd) (l 0xc6bbb55fc551cdc133b0776c18d270f00e55c663203102d40610882792d3e182816dda28985780c97bc8694c069199accb381406595cf79134f6b2d8d261848e2d862ae3318f10c96a0cebecca203ec02e103c778a965d4bda579a4d9065dd08140c40ad852f428368cc11272c0a261a3e0a5667d03fb4ed274bec065fb2aee5 0x96f0d2b197fac2fe043e5908be18560e1996243ee37cb515c0aeb5d99ede4c6cc354d3ea166045a6a1224c337de67d44a014ec010a6efa95a28985781e15d6b8e1edfdca180efb80b2e04d0a473cc3d6067a160ad1c4145f66192171e1852967d2f3574232d609fe0a664d97d402b68a2041c769ae589ea5d1320136e0356192 0x257b2798753925906990e88f3f00a0004dea9a1411d01210a7e11b61928816a01a6ee0bc6b408ecbf8c8a14ab8179b98c4394612254d321d17dc8699bea4147d610d647f3d841cab8cc6197719732e810764c1b80d59f4e39090c96a034dc6633ea1aaa1437c0a0e4a0d2a00fcc3f7d620f8d115de8ae95112f7d0d2f4080f51 0xebe107ab10198b7e48cc3ae3318196e2f87fbc3818abf84b13e17cef905070d471b0a1427c9007e2940275b4c8745a02204915d0dc12b47d0325a82e3319692798753f05640ec44caf75f7a345055b06e67ab491d433063450d43197f135b89d44caf75f7a3450558bae34fc7639a1ae869dae33189f045f097ccbda4ac2a1ad 0x9c9b3936a06c9ede35e35e358d3b1a779d79d771dc77186586586593bb27764eec9cd939b4ff72172169f6d3dd9c7b38f605ec43d8d1b1a360e6c1cd839b4f369ded3ad8d4f262a284f30ea054f43cb214341a960a9618e9409de0ed1b29167d8b8cc606592c4f97aa3e910ad8e1c199b199706c8fa34e814137b0a8e3326331 0x338e3386337e33760946336e176e336686d19af19ab19a70728cd18ccf86a7ad14a2ef9aca3d947b28f6516ca2d945b1b360b6c16d943b287603ecdad9d5b05f60bec6bd8d5b1ab674ece9d88db11b62fecded91fb23f6506ca0d941b5136a1ece8d9cfb39b6736ce5d9cbb50b71d71d64fef92f92f92d41d88fb10b6216c42d 0x69fde9a6311828d3d85c382618d3b8d398d37831469ac699c698c697c696c695c694c693c692c691c690c9f0c61a3f1a3b5fcf415888d1b8d1985dd8d1781f98d158d138d118d0f8d0d8d0bb400b8f0baf1a131a0f1a0b1a071a0319ff19fb0c6719f719f319ef19eb0b9377ead54679c678c677c676c675de6233a6339e3396 0x5112f491b271b231b1f1b1b1b171b131b0f1b0b1b071b031aff1afb1af71af31aef1aeb1ae77b483246b8deea1a6e0a7ef791adf1adb04971ad71ad31acf1acb1ac71ac31abf1abb1ab71ab31aaf0c631aab1aa71aa31a9f1a9b1a971a935d482a599046a3c6a2c334c14ac13cc11fccfaf097d68d438d4186a586f4302c2e0c) (l 0x6f4c6f3c6f2c6f1da80de1a2046efc6eec5ea376ef506ecc6ebc6ead782b411ba758a8dd18dcf8dcd8dcb8dc9aed46e3c6e2c6e1c2e7d6da370607fe09a636fe36f636ee36e6176636de36d636ce36c636be83d1b5b04bb5a4ad946d5c2e2c6d4c6d3c6121b11b4b1b471b435808d9fb001b3b06a8d9b85d18d998d978d958d1 0x29deae10c17b348d53652cd537501f6683978a3429e6a3aa8e8b890e0fbf45f9a0e8355ca022289d6354c706c7f2c2051f149b0e8a02689055323cb1324eb56fcec053304be56290aa39acc6537caf5d051727e85e1c171c1319e8e078e058e038e0185e78dff8dfd8dfb8fa1bf31bef76e8df58df3bac46f8c6f7c6f6c6f5c 0xd11530d1a7dd7356892a2cbe50bc570c8a1d9b98a68b2872aed450f9829280d5b1c3b21eb4d0e1b8e198e17828191417cba90d5b37c3856f603985efe1a8a90503041b4510721224c337c64d9c270f01a9f82e95faa3846f6926ca21514a4f15808611f48897a68746c61cae4b715f405fc0a7e11b7eea881675899e8c2a32a3 0x48006dd9f84496ed468a33d0a62f3730e55e0af9466f9a689294bb14c5d744d6f54c8a1d9c70fa22cb7d2389eb20156c8013acec1c4b5f486b782ad9001fc388e1ad61a7e2936c1b8d67444af34a0a9cbfbd7ea82ab862391051ab8991d838861ac61abefbd05574959c3f5eca255c91a643a23cfc3dda9ee0611352637c7252 0x6329b630b8f00ed434fa8912c088487bb888e2143546451a6638ae3a90f21a054b228ba503b46ca459f61547685239f7aae392968b11553e99d6b3bcc6737ca2194287886f0abe2e7dc5f43952628fb2b54eb5337c961eaa882fc6be241d1405f9a4eb0e8a02689055323eb1324eb3b012fc9587438a651b7c91a643a23cffd9 0x6bdbf202de04ec78424911f6137539c5293c4682349d9b1d1b1fe8b121b6b42c8a0d5734c8744718c717c013f035dc090ac60e81b216562850f0da42d289aba503b46ca3dffd8475eca5d8baffb238b609f60a660ace229851c01f81aee00d4120602b192259ccb054c54508ea054f43c16946b984d5d281da07f66ca3dfcf2e 0x8577420a68114c361cd420d1fe14337fb8bec26ea738851a085f51d114a4f11c832cee30ad666ca85026a854f1b4822f8e3f8eddc3c38f61314e3b85e14fb2b54c34dcf9c731c6f0d1f03fb1b0686834adfba15bfca471ada503b40b7a7a86ad115349869b9f59dfdc5dd6af39c670573056f5383a015ac7e3bc401a8d7f5c88 0xd1f87a16534ac5c018a4115819012011ebd695990cc79e0f488453103ca74cdd46e20af61dd46650897ea727ca123936171ad093e78050320f28dc43aa80469d97a0d9377c82b586c782b982b7a9c007fde2392e3926d4c0358f8723deda387615dd4d2100f03916390eb910d7f5c8860ffc856a8c8a35ec0b7c7c1b16bed4f5) (l 0xd1c188103716280e97f38206f5648e4a476e2f71f94fd51fd403fe0b84fc9051b5492632e281914531f55637ea6a9206a0cab6782e13f7ab1c9caf2043956bf11b8394e3946101052a5a2948a31fe12bc38878bc91f6a2020fd13460051ab83e930dc4043f38392207a51a5452612857f1bc0414d2d4abcdeac43ae03e51628a 0xd4524c048d8bbe09a9e7f940a29e2901b2e0b161714425322ff4feb85875043a53d5462160d999043106e20e95444900b053fd41415ca782e2b5283a5209ba80007ea25fd26a2d5a18bbfd012e72dcfef828bf15a1d4348d787c01bc87566858a88282a1f5a55b277f21bb6e9396668bc1c53cc1bdacee7f7de6f56067b15ea5 0x9759418b1095c133c984c42bf8de02aa916a5100108e02ca6b4ff11bca0e0101e51ba8dc45ff9ecb8a3f2731ca1aa0d133e9495546bffb402039512fefe4cd0875c050e0c014402c56d22129cc31aaa0daba4b007c939493aa44b350ab17561f400f9cbf035ba79fa02c98e5d82c79c00868ea0d9f019b1b36fe907e86e73c3f 0xcba44a2c13071c3f5a0874a7aa84b335aa8e160a65ab29a976922d400220020d6274cdd46e22ffc3c5a653a904bf912fe7350d5fc99a10eb80a1c180288058ada44250f8023fb46aa836af96e9469ceed9efe0da9ccb42417d59853c7003dac0941c0b2e18bf99ff266010effd54f0a8d82810826a38a8da3236e1fa3fd60e05 0xc6a5955b39ee39e639de52768b2fe46d3823dbc43491f839d62102b28e2649b9f0b3e39cef2d31c8e718b03044a8113fd43f5af022da4432bb049db159cdf405a91bd4b2ab67b2953b39b6f8fe432f4483ba3a8000ca52a013439ae48b5c8e6982cd9c172b189000217792c0d1e1b44c1c00868cb2058a580efda728e67bff48 0x1b94a263a9bc8dd4dd03b51fd4a25079d071bc055522d4a0a80c06d78e8181358b9594d6916a2894080f28dc5a30ff50fd3000f02fa85a743c8404a515e244135ffd232e791e1074a53a97ee73fc59ffe4f31f96f37ab008dea903902868126f02d19227aaa481b5650d036a7ca922a4928da730009ee39f628b488658ae02c5 0x88e6b52888be5c080b268000010bb2ca0e0a64a9b891bf08902ad620f54c2a53946b80555125eaa2aa1561e29ba86f52c990a093c769514ad80072944080a2a642aff661cb301c1ac46ea37d00030ee83d4f512824c6f85fb903f612121d0f3d0c1125408f6196b5028bffa465d3334096388171ce858fe0fea3c0025c2891b 0x1302b882ac8c0fd1475e294868f5073192e50b3a861886187ee703489884de46ea6e8202941f793f15ab490088512b62ef808a36a1e012fb068d788c033ef32f5503521562ff1491db1cd5eacf24228f0a662f05c27e2e012dd0de441ae4490574c0271495478438a9a4ca50cb2a94440b268008061d03f6070b3001f82cb0ca) (l 0x60233248af47826f2b2b019c59700eb45376746c35fb5e82c38794e9857b0245824c10154cd9ba830f10c42fd61949d47847da897b6b10f00b7ce3245732e98445c6b422b6bd0a81e5358834080a98ad302a14bdb04528745c744c002dca0f2da04b38c106555260a855895b281c3317a048519116535a1f86bd00c1e5358834 0x2296fe44dae028706008a6208cc91ea2a280ebd10102f0db50d03908563274ddf823a663a5ec15120d2bffd232ea9c1112060e0abf04d4a1b664b51f8701050061c580ea2efb1c81245c8ca4796ce95ba2205b06d2d4440b0e938664d0718056c1c151d231d1f352819553b636cc96a3f0033f661cb309d601fc14048e024450 0x10ea5bf84d0feb8459fc3034a1076345a0aa386c98028609343a8e8950dbb29fb0e166a036ad4a3a861b763d36751a274f9200a8ef64000d503922841bf674fd1203f5113601e7b61019285a31d3b0db7064aae1c2049b26b7832027658ba70e3e245149652214ff53cc4451056e224fd844053ed46d5877514d1af2614d857c 0x2c750da2248a91d5b1b4448d921b8e00265303bae10a315b1801360e9f38a905ea106e304750da2241dd000300402a0a842a5fa5217e27186f0202b6287557c906003d99e900429ebb3aae1b86c05046a7ba8bc36d6fe410ada00b563aa60b162a36c1c190db705ab0fa83256ab268e0f8dbf017ffa24436083f482aee6753c6 0x926643040816bc090899be046c009a2a583a049d671b4a8d12364bc39ab848daa860812a30b5e04844cdf2a9c6e79ae4758c011e57084116d100172bdf10788083c51015ec134671fc2687f642bc70b82e716757c56042c005dc91368cb2078073c74060bb18ecae2b892a21ada683293aa7fa898a01ec43495b34f976903237 0x70ebdb0945bf8ddb2041f91458ddf001b084902290c2558c689584173cac1f80f15b2475dd15234d1b81bb6003e9908106eba666cc3ab850750da2247cc9c064b182368ce0000c6382d440c540c036a75ccbf02444eb0a085d860ef9b834934686e9b0942020e943e50fd5ec1343ade599c2e570945826810eb5800da6adb550 0x811449cc2ee4bf03c21aa222d98096c901ef0b00c552b40d7a621be698054a3d81d0af1454008d13352c49d9d5b3fdc4f500d1c51e95075ecc07d9a0e63bb8ae3a2864db535948053894e150dd4c552d54485d8e876201aa280e3091e34d7f36902e120a39860a43947ce81e50f06e056180a1ea8559d832fc3afe091850d243 0x240ec10c745001443690e0585a11143f557913013a38126d4ac0263285b30cbfa9033c4e5b4d0b52894b6524547b50e150852855f2c5013ebb91354e351257626c640a9052c044030266cec582cb8faf6833c08d46f18245c292583b0ee617725f8d920f0e1116045be0fab0b000f9021a6ac61b8cce640dd728cb661d5c283a))
(n (l 0xf6d5e09db8980678fe84dd824ba928e1458a029150d53ed48050f57a82c60d00c222a49a87ca69490412884128629f4a0928a028d4c3f026811be9ec085a2fa6093b10ed40242289990a5c291eb1303957cc3b5419526004b872d205c8380828a0285493528d440304e30943a028d9b255003552b019ac24ec786c982db8b2d 0x26157b03003a8def00cb6b098558c405008251352554f3ac05812c1e01b269d05c36201c76402fe816fc16ec3b30e584e99612d4051e7f097589871083e120b9e940fc26cb656682998ab187ebd4112525146f5802db237931490a17094b0521e000d86ef902080a180de7106a1c287848177a0090ca1d2337c1353785da899e 0x29891435fe0ecb82e586f9ace7e682a98bc70e94855fd122c0e9893f44450db4256f42f6a002b240d81fe024f21543f48aab844001d2c6486dd9c286e7b6a464801582d189add90185c105004e3a552014593dfb03fc27ca27410beb80684c02e39c01e4a3c0c33a807f8bc0976a023f066a94ca764cd9687a9faa41287ebd42 0x296d6136ab1886a0148a8e82ebb6622eb1f1c20ecc352501bee501d46400bcc129c070b50147899e9506fd83d4550df4174c173d86a4a037dca03a8c80179825380e16a028f081cecfaa20108d959fc33d49a525951153fd626018455497510948451054f450ca24765383b361e18620e938426551053f951452594fe19ca812 0x5ea006119526d44655190d471b0a14280fc527ca226c0be9055b2828ed7a324db23b56197d3571788015c6e6692956a0608d5205552db2d025ea069896a012654875d0d00546149a550c785211340066e88769c3336074400661980b182092a9abc24e514b2b2f32141da30748c31e1319a0bd400c22ca4c2916a42a884a210 0x85b66236ae1003af3664348cd019e37ec09111724bd9444d811920b96bdd0f0e509ab85432b80b1401f0a545e0a62d469a958aaf3d40269515540d48851154f851c93ca11b39192b2035bcf3100088aa0236bb326ac2e3853a402acac5455503522144558987c28e40d5b584f2ac61127fc32a956fc52492e244288aaa9705cf 0x2ef865f1fd09fb3f86b2826e2fa801812551c5279582299e4a2063a8006ab183412142ef865f1fd09fb46d49d53f86aaae401d801b82ed83c238a380c921c2028448462bccaf0157056516a228048f53c14c45ea0012e876d62328341bfe3f86a2bc81437ff29e0fca3fa13f68d2938a280ed98ad558c475588a44055436c206 0xd0c2c3a8890432394abd9880bbe197c7f427ec0ff0714f553254fe1b2af23fe003f0cde21b8bea93d6566d30f133e9e5a820d450d964a01f8def07be522f5001d563d0edac4b58980d11f528544c56c822b6b0a35688bc9cb4800fa8a022916a3f0246cd752c16cad92895787e025d85171e402632808ab1c4cd0edac8b51214) (l 0xf8267847aa159b1cc9157004c0141aaa90af305f876fc890ac1d43f08b09150cd4dc34682d38404a114945752c0232e86bc1300bc61cd260440c11ca6204371717fb8664a9fc3656d600372b8007654b62120bb61c0e525122a193b76521630ac6e6380c2d6399866e1a3419a8808edb8d9da44575149446550960030a8ec915 0x2c949452af600381836562ff48542ed80238ee580058ec59c1e0010c9002f5bfc290b206ba4f90e0f20084875070589158c905cb5ee8780bce5116ad80292fe29827e0fb8006c810ee3a1808095afe950f20f1078378a9a90ea4a2922a00388cba13b866d5c127b6ecac520602f386ef007e19bdc38bfc1c53d54d953254b25f 0xe0a4a2f14846e285eba13ba676fc2ac36443287421547953a9fa0709a447e76808458d10f0a012d872ea8dba3db609b2b14803f0cde63b86c88650e842a8f2a750845d78c02345872ea8dba3490245263bab58df3000b240b3828001f866f70d53da4c097c5df25816bc810ee7932c3f448a862ac00815579114810f20f10a0 0x6c9a74170d88071d900bfa05bf05bb61cb09d32c25a80a3e12001e93070b9480483bbec28776c3705c72454fc38430cc773a89334240a4a9ea23c8a4a9c38ecb5184a6c91a4b0a0485f8232fa8ac23459dd774c4d9cfc038a2970cc33a82678bbe060d9532548e58bfc023ca8f88ea0e0b0282455314384c432da0d78012dd52 0xbfa05bf05bb0ec36540278d451aac38333d6a0ef5ba61efb1c56b09090915608779c2ba88093871c4e0a860be64e51048b0304c2d0aea292a70e388dad600f9641586e3a2066aa4a88cba13415133554dd5ccc2acd387d048671584259862b082b3fe83bc60b2670021a1c3e1fd470db024012dd502f785340a6753033e0e0 0x35d7f94dc2529097b088a40efd8efb8ef9a6a15c48d414126a014d182f9d6c8368246c981d5a262122ede0e2a44358b08d450188f1b258b521630ef795212ecac02aa11a8a012bd2612674a996a136c74f4794f8d8dbe4e2d60a1b2d169e018a2e7814a2f2c903cc1290a946a42a9882895d2912cd4c3d06c9a74170d88071d9 0x4c4914a6514544249a8a0b010066e883c21980b3f027282f9ba21043514e151c6600fd825782601e2499a938217ecaf0f0180c5039460524944f52915f205a85f749078c941586ba9dff46c822072a0118d44c5528581806c48d524d402ba92cf36815cd9091a8e2f1300508b3c2ec60fc8395088a406f186ffa364e007b587a 0xfcd252ed472d800e0609d524df3037670af0e2ff3894ad5ea0082ac7a1db58344a14aa51554824ba8a8b210a55415fe13e46ba3854ba558c5451c92ca29ac64ec590008e798010ca5a2e57fe24ca5428a6a072c4401d9e4224e8017fc00dc016de5667a81abff125529d452584b841c6e1d96a1b95d302c986878fe1bca54ac) (l 0x5a4a78390c783c6a22294e14aa6d52cf0500c62b7638fc396e6ad24089e14a8a03494bb524c9d5001c71d954f1cf70a08258d1102bd51b7479b2b7087124935663ba2cb58191e1133c2f96388708782c1e0815a5892050754600e108a5dcdc3cb13d417bc432805f2903c0e1f91b8990e13c2cc77201c2950a945036c8de1240 0xd4d3037670af0cadd8e3f13aa396e6ac035873f24899e8b2d67403697e4bf41e1b11aa0a0033b0e58124a95c222cbd15244ceb01d8e1899e2187581bb3857864ea807e3c226089e017ca40d356333352d3cc448bf3981b8458e12d21e17610219664005b5340e91a68f099e62245f86e3984c808805f2908614b03c254a8b014 0xe1b646f00c1aaa4d28aea16a8a012b2f97739c918b4f01424827148c5601b31b646f00c45fe0d343b6b2485126545654a94ac51405eaac731031b164f28acad2a52d3cc30f585e88dc22c709fd30e58808d522b60e9a1e1f0749e629688258d1102bd51b74e114062450d7f8be9282924054a5e38e9b79801048bc400ae3732e 0x91373351095946a182878490227ffc1fd055f505f850fa24e40f326ac9327fd64f4c1766300030502828a7846af2c0c86ee213a14d852cd41650bce1bbc2f514060aac6e23aa59eca003924069a19c6dac5b527545a54b94b05a88888df4062f444faeb07ccc33356e62f3105397f805a539d4b25459693986102c56834b1f21 0xa11252c0f17569200378a052714a358bddba4810f13a6642830d735f9cc0444f10314d0dc4c80c3cb07280c0628149c528d62f769172c2b177a38b3e76a6200de281472589c500c6888e4736c8de0188bff7312b28d4305113ce5fe59840d44f60444db2378060a0545969398610e5800ec00dc56ed384788cacff3045911b48 0xa969e62245f86e013320836907218d441d200b62cd4e4fa581e0e85361416524c2f55ab1d767d6d9f714a4814060aac626792ea4faa04003eb1869accd024cc1c9e519199f0a1e6186b9afce60222789b82c1762990d22e594d02206102001f58c34d666812660e4f28c8ccf5cd7e7301113c4dc160bb14c869172ca68110310 0xec590008e850010c04ba004596b0923b15c0bc1e066ae583b6fbac0378a052716142503c5e6e961abcac30394d443a8f0178810df4276e72efc58826080f6d3c5fc1f71b14a18bfcc153c56ff869943e727f8615aac9e6c2f500bce1bbdc4126e19ade51a9d0a59a82cab1899e016c1d223143217bc982b84520017d630d3599 0x66f9a503f90a003f730c47f0f7d940a7e6c02180239001d81ac64596b06af8923b15c0f00e91e3b006f140a4e29e37182bff157daadb397d422b39e332abb025e4ac51d9f7b82b4a10a1ba461f9590ea3c04442f0df539604ef104c113c51ca6fc1f71b14a10305028da94149203052f1d401f3b850f30723ace0c6c844c117c) (l 0x43ab063c3100bc13b64573960f6cfdd8e5e9e2a80c48a1aff17d25052480c14bc71d36f306239401d330c56a0fe44c00fd16042b6b0762b81783c28e0748c1534dc31d767d6d9f71493de4fa81810a8c9a54942141b800b06790c32789db52078fc04eefc4c10729bf07dc508182815f350a82a72c5e5de8875519304030502e 0x6102018ad1c140612960b59d99af00c140ae130e5fba0c9c9350bfe1cae22161e10ea3e200ce6dd0749160287085028063428221634443a888baa36eaa02840c146a0b2c4c8bfed61b4b5e05cf7540c165081828170c438ac013c7f0e850594a05508281c6eff502ca0cb807e59aac62b3a60ad2a52d3cc30f585e89161b8fe8 0x1a6793c4900266b9e4b6e6184c2d788a29949ef0483ea10a84fb2fd4e2183c01cc056c03b94a44c80c62cb2528145d5e4dc308a20b694c51e471908d300838a531406145aec0e0023a07ec09d4fed9959bcbc942a1ad4dda0015e5ea456b001638ece13ea2e2962a6900ee52913203175427d807338652a840a0f297ca056c13 0x18d1aec001610ef53f801f86c8a651502f0eb5639093e174c173c5503800c5354021a653299ae001c1429e5735ab1246f27185f2815a546084d1ee00ca483055b1072d8cb4185c64228b5d87e07140200602c4eb6557406b5288bf6050b7966566f2240dda0016c4fcd004bc734a75f40019fb02855354f1d9e53004a909509a 0x1c6e8f2d8454146c4430c5396061308e0eca3ba8c014942c344148593b2c72fb1344a16001abb60263404b5452550c0ed9c48834a71300384b809b3c85cf338599fca6e2a64a59a968a16cc32f85c2dd619477afa5a958001a8bb04b78b5061f02483865a1cb60c360c2e0fdd760080066e8814dc330161fdb01bc020e294d50 0x680137cca952ed508f28b4d94b85338192191ffb24c13ecb1cbec4d12858008aed809818ac98aa86076ce2441a5389801c0269719e45daa6ca2e7970a5999c283c2204b9582dd526500fc1211a04a702992af18880a76189c42a0a4e211020a2985833947954014b551e142c086000ff52d15f0498db8188c797c06a9287b06 0x4c39106336d8091b700e730c73338399c00042d0f54154ba512b33153952ed48e75585c2f95e313146300001381050a397103ac0665ea972a120f319bc45988811d445471a1b14031ba250b01c6f098398c18bc161a20a42794101280456374146ce342218604c12981858688292c3f95018f0b0ea52f15300267120494b307 0xe54dea14b238c40f1551d77005aa64a904a111cde0614bf5719d58db90bcc4305626ec3e008018312c14c252f9552ce3096a9a26a342ce6c56594714240633628a6c088aa079cc1314f4430e34272c2c3b9463008268329c8a020bb5128f1a9ca4c1e6f079e13031184404c1cd61cdd4e418dc79ac21f84c3cce029f145531f0) (l 0x20994903a476a3a502f8e670200002168b2b40aeb07062a805405309434046020c1534d4da58e51cc826205f609406105150403187400506470400106177d3acc2114eb9270d1536141c186a118f6a020bf525001fca7a145463090190c18fc01ec4a07398031c20000ef85c23948257c818ecb00d0394418b978aa460094cd4 0x6fe12d1b504b8ce0e0041bea6c2994a632ac524525048efb01e770aca31800010e0e8a1a640c3cc2114b60523a343d4d65375404188a0e0c852282aa8c673a07063a830fd802600412396112f039bc0ea864d555094c4537154ac340463fa80830d48c0a0aa8a38d4dc8e562cbb2604107e6e0e77201b21d44aa3c4a72db0a8 0x98cee8eaa24a63a8b0a318740c96011600f60000efc7a8940e730b0a318748ed474a3840001df39d40be6108a00423a0b2703a1ca6300c5e1884470d8a42050d0118c48253798ba0616a262c11d7ae042a6cab1a826044a73a938182a9800268a90dcb0fca106d143d4a88343ab82e94ff51095c302fcf4dbe65039845154c75 0xb25225415540110b154142e3488553cfe0ca6b716c3a337d4dd523d44642c2cdc230a9a84caa92c65106a012aa0193dd2254515a3ce8d10523548b55214ca541546300071a3cf6098112c7c8b3b6818780c0d0e20a60b014d1354054c859508f0e65948576c52fe354148750d94d2522d504518c060000d18c220d4580a65160 0x9c42291792126f955434083172f1548c02750caec711dc00d48290ad52f3950e0719f1b4146c441e83480852c3308364eac15b103fd62052581413761f03b535d492e3f457ec1327144f514140400c56767181034a40fcea422152409ab2405036473d91af3e14de5335552c007b8b2f94cc570c25aa690ace695299bec563b2 0x33be3e873fa13f0111a07298c094066363c918382b1d47a1c023ca8a3b801a3a1380a28215aa5e230020041238032f82e5083675a800f2b5e97a3b54d837e8d150a5432daac10ca012aa18d020da08dc823022722dc286992da1a4b0ea087fe30c3c52d94c555556523943b535d6fac9054e9432a5a99aaa96242b866828c071 0x53867000232a73a83834944148aa8c033954d533d42538822889c241e29b4a0024606673a6002921da05019aa4729bea0428a45e7c7d226a86ca28142694a9612d2151215c3709a0be1974a3ba808040880cc537940079ab90d12eadf200880eeaa642a521b0018533e35554e06380ed4d75241509518c0000cc8147a858606 0x26955f511540fd9acbd5a418d20745c01144929912f47b2ad4a5939101025c3300db847874a9aaaaa29acaa1a932a702888bd20007809f3d26561d041d2832f9205278cf074180e036a162b2641008062a8129c684a056a38284c3d1e148d123744a160344a99360b0da34a67a866b6268942c00a176c08e86d50987a2c69aa6) (l 0xa244479872a76282aa897a4ca010a824aa42a6d2936b61982b4d6216e71cc0e89507a6d00b9eeb8ca5491d4832524555443a1c3aa80930048f6f1188c032d8ea4192a0c03f6423db83755535540aed80aba44a8360720d7534064a936ab0288ca193dc1a3cadfa36d432d8315460832a81e977489516e143b686e29b05554d75 0x846e18f51a32816156ce3193e1050667164010a567a2a08aa72839e1d29a55bda0ea39ec003ab5b103666aa4ca76a895e4e2da6ad29b8a6daaa5d652253882ca210be5a419e64498a17c82c502b431404b92cf0204f0f4f874782c51cb70d160eb017782602033038410d1593da0a121d166414080e2ac505b53dd40e0a0921d 0x8812b1645875043e2529ccb7d64fa8480c860c7e1cc944e5d219bc1724540225803a1ca06ab3980866f0102ab445c0e13c0b542454a8041930cc04da12418f4bb199eae2be468f53874b8005858efb04d4a537d6c319dd5dd87c025cafdab9b82b1d26137658ee42a8a0984602c46e8942c071bc7a50d94c254cd5365a0c101 0x37c8e05541fd56a7c6d051b11362208e37a80519544cd0eb418ac03a1c0032ead438833b95ed8efb3d56690418f4ae2bf6cc4d062e5e2a91806ca195d8e23b801a905215aa5e72a1c022033982bd95586aa6824245628146f9009f3e4c6d554580b53889b238aaa0d540643c6c77db4820c7a5715d3a5269cb230240429619b1 0x290189c4221101aa8f4a1b284c618291a200c2b0f92ab0d547a58490492c521621aa872832e502a08a49381025001fca7a0bbdce0dca87280c28b981d0e51c6fc0c77ded592631826a5282019dd544dea3ad1eaf067b1ffb3a90f8acd1c448c074d8884b96831180f8a1b28e8e1b286576388ee006a414856a978e0340cc2225 0xac3551b54630e8192c022c01ec0001df8f5059b2503015fd8daa318748ed474a3840001df39d40be7acc6108a505aa433f874005b94c600e0df571bcbc0e9f06aa41b8ae386cc2367ae2b9e1a162e2a105066700852b3d154e5073c3a51c958a5e5a6490008039da3621e6f968d780c439652252904863140a8372a1aa87280c 0x534cd514519dcd01b0af870adb81fd423380237c8d863e8e000a7203b443eaa642a5208cb703fae383bd42ff3c94a67c6b22894a73293ea8c28c600006640a3d42c30325033b8089ca630180b53a05b0d556b5c890a7b48a30a318000199021604a1ca38df3402a094bf18465e3a6582130f5b992b90d9472d36511f6503b44a 0xa5898c572d062300d9551477003474270145042b54bc8c1ebb425e3d28ea3457e0112f4211c01987aa07ec92e522081180305215ec10d955a74a301495269c343a4642fa954e78a8e7e3275440f3c95a32990ea087c4a53996fac9f54614630016d0260683648aae08038d2a7e2420d547a5c89244060540d0331c414c161340) (l 0x5b70310d1e0d164e1c5f54e155443cae4a8757875587c51c11ecb426e34aa3001563ad1109062c43e94fc50cb54b2543abc02ac3aac496830062c43d8e00bcfc5148a446084aedca8591403f04369d2934f0d6770f61870066313d7e3b90e2a8c7545538e7e3275506fd0d6200ab1dcc951180d947a51e546951d4e0c8e00cda 0xb8e02291500166aa83e298884548c059524d64743cec44204600f4a1b286ea1d28a5866e9a1ca35a8ec3407e3afcad783eb004c253b540071d7621bec33cb3c374d62162d6b02b809027526903adc02bc376dc1474240808f0eb3602998f588167a302211f8a9913a50c8a44608410dca8591493700fc0341188bead0e00cc3d 0x293448d45d5140772930a0ba808f0e07011ed313ea3e28069185541d9624d6474622408b2a3a8d15f8c01e943a51d8e14b0cdd31a54761a03f1d7e56bca603eb02c016e1d06278cf1424c50664d00104f0f67834982d514cec44d03406617f81c0d55930e97b640b1444c50f85010071ac5da3621e68d78242a094a8c2abea59 0x20f91edb38e8ae024a1e16050aae0503b2fb5ac1bf49bc610932a10b791c938ae11b0ffd5232702cca24aea412bca2c9b5d0d4f50cabca702af5a98a4e0d051814bf717d4501e2a6faa44f30f941a5719355b00f09ed76d0921048a6d36a0057130481e1600ac3a2fb5cc7351a615c491499511d7f845700f5578aeaa4805018 0x87553dc61daec31dc13447d65ba8ecf785b44ee3a4b079022106163c3b4c21a66076a92553c3eb0504c1200ecbed6015814121a6c6f14a5e5c57d68163c3b4c21a66076a92553c3eb0ddc2377a6f83b3de1619a934d489c7a68c1d3e801763c0b029f5828dab1d57264e3aa80963a00a4a111d01066d07752423dbe0d2eda0da 0x5b1e9015b0f3693ae044a512141b5021069b1ef71ef35483780563b2866a2e35a16ea0c1015d69a43fc421188500fc353b141eef2905877b40351a2b47badfb1e8069b10078923034f840da4ca3a2c2aa895e19020302b44e3d20383ca74c2bd8005240495da2445b12de6183dce4d17706214eacb7508544ed83db050b0287c 0xf2c0b26c7850d9403915499aa313cc9c1a6a4f2898a2aadac4a01107542ef1cd5956983b9c117ce4d703b8c030c2d034b8027d6a1d0d51514ac0a71286af371e4ea896a4f6ceaf1dbe7cb2702a2dac1cd280241c5450d32485252da05703e43b6cf5005fb6806ab15c083e21758f60a2494b0a9efb098e8a2e84359cdb7ac5ac 0x7bfc45a9a8f703551ed438592d6a42603dafb5cd4450f527005fedf012596d83715e3347999ea4154549c200033c0ff10ae62ff3614905349563539541f5159dc3d091ea7b29d0aada940a272898aafaf663bbc6839aaa1abcdc79a6bb175e1be1aea718eeb318a593911400570d4699230ee4e91080f2a14a800a16ec773822) (l 0xa29f0f0bae963520fc19540073b934c3c0cba29548e534141a6e8cf9dd0766069c841ea160e83fa454d608ea9c8a512819e780224c03071ed5d27b5b4c0253a42cb6d306054c9e961f0b1f072cdb4a009008e422f94b07758be4e4631ed7351143d40bfdbe4e03914084512860eacaacbb3e061a8772a4d08061f024fcb042c0 0x4e551d52b895a9de86dda000f021a1ab17f903e692ac6a72a812ee3a8b16d0d89263daba00b91aaee87c6d150f014aa472e2297e21aa51295c4ad40f71954501b0a48283ea003b2c81118a4994b0d453e2e3e26d49021961a8a176f6a0697230e40f808b3812817c00fea39c8352bc32c0d667d019a0c3d8d5a58ab29310f0a1 0x45fecb03349a0984c8928472be834141a0fc1ed4224d49284729f1f160bb14c869113055d3181ed6644d4928fa08e5521182999b20da061e67a870b17ff859d59a8a176c359b6a32c0cd005a552508e57d00d07e04400567d1b502b5ba16d03eb1ed58c4909b3463e6a6c08c1036a0baee5dacd906d1fac736f83bcca8a938 0x8060e3daa10f6bdd078057522d1dc9a614abfe3fa11cbf8ac410ef77e00d6e488ab20f11f27167b1e1434535145652c4b1251a614aa4728341f81f22687c8c1e21589624a044fc8cdb2c045a188f6a86a9bc715c3551e9438591961d2c69852afe427dd34dcc0050c1e00e600ee0c265291308d523957acc7740f66ab9383495 0x43493449915b953c819ee19e627bc5951e06b488fa9cca512824d452454026d295810b43d46253a9421533547d502114ca2b13245029f2b002331ea46a87ca92126030a06791aa6d077f877d8fef26037ac27aac0bd98fe8655177f52cd3524146651407ba8e83954c772854ae0042050ced43eba59518e6943c2cb2da086cc9 0xa244d1a88d1b802bfe645c7b22a472880ac829640ab44c630b6ec3820ec40507d435d890523958d5bcd61c4989206ac4f55897b30046d4b551c023c0c31abd582059fc005a40b875a83be040e75127d20529d47f433a807ef9625f810bfe126a8828d0a6daa37e091407ca946a28a95c5794226aa924a112afc09113ac296196 0xc0ab0a5428dae54f203c0ecb952708d24d02c28d1a090379d79239d42070d765f80fa9582607e1625ecc6353ad5eac5df481403f0d7e1277122fa57cc8b8f23943c2446cd052a1e20409007a5891346a2346e00af3e5e0d763680100073a83bf85a3811d6a13bfcc8b8f64547839e174e5080a11ee2d547024dc1c52b1e946e9 0x8d0421280231a2a3a0e95d4b8bfc78596053a8a96b429d4a3529baaaa7ad4a094a17926ba928a52aac8bd98eef1a0e280fb50916bc0e638cd262c45007704ff7fc251450549978293a948a11a9b41dd60e8063a4d41b0c911260c23452e4c1202529a6150a3163fa8cff448be946ba87848814a87892005a70f4a7ccc6e03c0a))
(n (l 0x148c998a40f0258a88e338beb69072582e1bea782ad6a76af852b509d47746d0623185210c31e194b2728480a1240b8a3c4c341c3c3cca2b448667b481720e6140903712253a545c70d3e019606b7861c07d89cc681ae654a19f5f5ad289da4e91efec8a884a6ca9daa28affc0855eac98224a1afce18dc8387cec1a7d860f9b 0x246340878d9c9405212f6111483e81e2e3c009740a6a559014a2f788d258928212f9d076a5db95ca4b2af59baa78a9c6246d54f66566a33c4083ea70a8843c38afe94b1498240490f98a4ae7269a2a2cab4ad45a32a54a8aea9305555b14ee504cad550d4932ad49851b94501fea1429b4019e4c0ce16464e92c1aaa6c28fc53 0x4725140930ad55a14e5537d49c540d42c502b67d0c21ada0cc0ed524a3e7eff553c3eb0504428fe887567815ac6892322126005c314a48a55ada6b729e0ab82824705140b5ad45a36a80a854a42a8280881b1c9630a4bf2852aa62918b3ee662905f8212fcaac94d4ab2393d221aca1da80420535562ff0476357330f00c0b69 0x444dd006b006cb025c0016a440287cb1aa6b78597dc30c63c7d19323ea6da8e3aca110ea4e0fa788953ab3e966e5ce2567d48c43c7d957ab30e084812e02440283784d0fa39d0044a4c022529b2a143c437b65846d3269cc0793d0869984928069a4e409c3d2bbf17f8e49824ca9c2ae0a792adab5168ea8b2a01fae4a191c5 0x4a50d17112b5903038d253eb67900520fd436b806b8e253515c67c39f33115f927290eea941e08cf56607d5c3ccc3cbc034d272ee03b5c1b4c756f20367b0e25810911a82edf741f844aeac4dd10aa20a9c2a71286cb488050f96e1da6603807e66c67826607907978069a4e43cad6f0793bb861821d40e52703c8c2122255d0 0x489af87a1da04952407a19d30b5532cd251d9424661729444a80db6ac1e7e9118f07e56400556bf2154fb194a2461e44429a4a6823c92729cd4f58483cec9ba4f10e822572841b6c43a8c49c002a8d2ad7e7d7c3cdc996c23f30d969100a17053c94f155b56a2d1d57cb301e2ff348712882a412894a70a88aa19aa404515135 0x81cc2390a41e96f8b0cdcb4826f2a418a819e6f00143d1c5a6c955d8cea54f54f654214555c50862fb45d87d9d31180980e2441a3380e0001f2aba29eca7aac7eac30c153019c3e5400004d00c609be6b129d0a7329e8ab9a9eaa232a983783d1c5a6c4e5133715a599b40fad9e112b22203845289ca6d2f78200211c0010958 0x3ca9d4a7c2c06522978e19a8bbe01f8aea47a857f01c3782a2898a0420089011a514c1c0280200812609e281e147950014901256c41409fa9f0a19aa35eba2d45a48a8528c5a204c39824293c02506ab45dea12e0466942087d9334143718dd5261406f94c120a1b7c8d2a9824149851e9e7d81bfb509460faae040c0080c3d) (l 0x460066296102e26442806714353f15b2ce653636dd168d81fe4da9c6a118fd33cbda4a0804183238bc7529f0a8167dac211ee7785f0f40c460894845812a01884b50fb6282a98c80e6a108e6270d100530cf00c4213bc3d0dd8039ce40505530038caefaf876fea314154c4b001360c3cec58b7c3303829a9a001009e56823c5 0x80049a00a4a4ba8a6a199f6f2b29a84cd7700cc2f4a3b02c7b01ea624954c0a0aa610472696514aca518cd7700cc2f4a3b0521cc129221f1709450dce8b07120c565a764ba8cbbf8b2f0762b9695af25954d550d4fc56e8e3388801669b04caa30538b9647a7e09b0d0138a2111a3ecb393e42255545819225a0e0443c97514d 0xd4033589462688341479985e56ca47e2aeea7caae4a7e0df56e13987393987022e1182715382c07287dfc3a0833412923ef63c102087af9a84fd0cc2f4a3b0fbb8995538162a83f003d08803965ab9c65887ad84c40cb9981eae5e944438880e4a120c099e1308348d1a82e4a06a4ab12d1f7327eb71a8b979f7c54d25c443fd 0x77801c04a86a9faaeea7caa32ad967328f7bca921ca4b2866ab4baa2801509846097514d42c344148a82aa6a6fa88280402050d53f54854f8512fd02f1438ce88afb44bd084101a048031be6b329d8a752940e3d9c1d7ed113a0cfcd8f047e5c3d6c37996ad9985e5452c6009a87b1b2e47e4c1bbc1baca325347e3c7e2c7e1c 0xa0f855dd4f9528cd01d4a5e0830bf6e2b80172bdef5601651ab9683355afc4b5378092d360705350992aa7e869286e31beae22110c3002160114067ab4bd84a8b31598247557955e95284b028300b03800396a111496fd24240c098161a20040dc63e1441fcb13509cf597a40e9009c9422c8a4963daca6a97872d099ee72149 0xe8280575c118a0ef50d94ff54c0bca9f6a6964204750292b694d4bcb900109f20080e687a50dee0283dbdf130406609215154053e550b53b54585040a8a936a4823c528c1c14a6a0623ab6025a004061ec0e62a5e4e29c6b392512aa94d2f2abd2a508d25135216a6fa818e6face40402012fcfcf9382c0741654902f1421ca3 0x93a872080a8b8a71b55eb5ece62eea700f2450aa88abe29fcb51694a80834a08b5dc7e99e42ca9faa9709d54e05028a040b1617da608c5078aa1ea1c2cae91c0a2aa1cac94e260c8d03851d543540157b53f54301e2a6c13eab814e26c57142648214949e516158e246000202e42806714653fd4fb56cb5dd6a2d2753a54a656 0xbc0019c24c26d8e9e07f826b7a940f419e8a82aa02abead45a5aa04b904f27aaa98aa42b00a812a26a1e28f7b0f7779491c05875091ace85791ecac4302b9300e4586c3006fb00eb0989d1407a3303d5cbfacb48fd38f54a92a28e8d0f44d409143dccaea9650f9b44b8b84ca8a8a2929fa34b0946043b3cd1985fd47607db95) (l 0x3e6d1c0b0b172582aca23a26962df0c8845c518a5c14f95d862eac7eb040a0941008333cbda6284195300b0b2c1640b8a311ab7cc5d51815bc0008426ec200be172640720918b0ab22133b54ea51cbe6302c9a9660703252862c99513805256d29a8f25719c80084021380838ac2020053222f8210412c900dfe1250f7f0a046 0x3f7e5a9d175c10283da628720b2058517146ace3175402020c10698c6901f33c9408507099502091aa4020964809285009c18156a709b63a7adea7a2a02a503b2ca360d2c20ac6087679a330c1a8ec751ec20c44e2cac96413aafd0cc306a1c1c7eec3b07c181047edd163a9c249058aa07ecca1b348fd7a1397124e8fd5a5b4 0x455d8ea05753a1441402010097e1f6cf54180f445b6c07789254995d141803858735b33521103a40267ef4f00742c0c1d4e08ba09580b0a5228f6b0600a779920a4e2153a4a4349c058529155a51050204a944bf1594934ab2a44ad9677a958b16f8f672fab51696a8c0a177a02a496e5a1ef795240b17543aec2d2f48d2855b 0x8a742a4ca03dd9a209266690b0be037a126964138a016a13f4818380187b0008730127ba3d1501572d65489a54bd019e2e2a3817142c3a85714e8501008101546944bf7390b6bbd09d563879a518fb12659692fa0e1e2954a458185b6ce6525cbc91060438cf3519a5096800f309a84cf36d4e857507325d43e1c9c09d52954a 0x182a522aa2a01f084f06cd807d85653394944b9b7886c13c679162c9915021fcd9124fd61c3451ab78ae20d82010614a540d433d30ce2759d31ec3c4f911f0842132a2b2e6a9c00b80c9fb0003d08881c1b97020146200103638f36ad0009bb524037fbb46c4748c2a812807f2d06542943d547079a7e8c12b06a94236d54222 0xc27945b5cd53807a06829a2a0505c0009bb5243b4565ab0a22215cd424500899e0ba924e4aa16d72841b6cc428c5a948c35d88214b9004385616260a0ba910a281195027e7239aafead5a1994f856cbecb14a0ea7aa964bf9685a884a00284800b4d06561550751954415278cf06cb9b85480ca374b89318054c55d819f5870d 0xe94f31d14223aab5690a51a14445a907f1c27a3f8600d04f652cd58051cd5ab484a81c3ccf9592033aa10a21ae9867174c788f63e447c29eb27945b57019aa171fb1584211f55e800cb0640293b0794e98009bb5240495da00339f650b804e9560187a2ed52a13ca2da93030d729424a9d8c42e9867174c788f63e447c23317e 0x53ed6dac1a561951351d55ab485ab16a01115438045b1fdf1fdb7ec0211958c9b1a83517618ee48005f812187cf70120b8ae9a599e1cc5ed02814feba6047f4c015c014c03012052b22162a82ab0a4443fa80cb39682c3805f808466ff848ac900a80081424cfe7871f97949074c5cf17be0380026ed768d887f2d214254f753) (l 0x43e2ccc1aad474c0029533507ca4d05e54904628a06f89ea1cd58a53ab2fdd6cdec604ba9870e63852d8871a804088040972314500d4a8978017441e698c7e1dc5cc5b0ea90aa4524548950c542d41b54755c673e54b653fd4465179414300a787428baa76a269690e26529594e1d3d4bbab864528a04717c398b203f66044f8 0x4235a8d9b445c3579b8f3e9512fecb0a954a3002c02faa98a68091d16480d6aa5214d12f02859000ba20f24c13f0e62e6acea5f689958953553e945cfbfd5b5838a5bab16a86aa18a8f2ec680280447520d234d317439a9bc08c5e55c8200087f8c211ee7785f066accdd44040c4015a9092a16017940404645a918ab10ce4f 0x5d31257689110cef146a3167fcc126f0b4c51100305982e0fad5841c5c972a52b2f21257683fde32146051f267b81912e5628a423015ad465a096644017cc2b16dde67d12a4052a4113c502b609fd25283e3c0507b5315cff592cf378e0fabbe19ccd9d84795f8c2302071980a58329451a8c0a7f9d3932164805de46291aa28 0x7c50180928a42ad45e52c0b2286789018a6012570d0a42ad564580e2ef0a83da82ca0316452ad4334fd400795af2cff374dea55100ff3343ad2be8ee20c3195887841ed517534146751e3619dc3e5cb22b482ad46850496c30f961a1bbf0204b9644d544bf920177990bb41425f10e361336b30181f58b856107174bc92e54a5 0xcb831b1794a65159482785c464e631f461580c0622a6c7ad68f0f009a2590a087cf8434040cb99d8a1c8cde23003eec14794133a9595cf105da82a99ae8a263b258dcb104164cffb87cd9331c93c8b14541b037173c28a2a803e882ad1e0cb950f08572a980e3e4d543e3c6bb0ac5eb0e1a2df71778beb100b00a40ccab568d 0x10645d8cf18a6709325a40425be803f0e4ec8917c85e502b4f9404b92cfb0c2a2202c8bfaa6aa0404bf04c7951ed62006655acc6796f11c30b3e063d6ed87c133c0a1c63ea0dbe4136b0a4cd07231dcade23003eec1479854a099d4aca505403fe7882ed3341b631ed801054dac0a420f5d200f0bc2a6abd604cf64b1b962082 0xaa9d69005870066c422027ea3daa2ea096098f973acb020414ac1444b2641a56801c3ecc360ac51f5e4006d682e1d60641f569797061cac1c5c151106044bf1e562006655a892ebc2b70e032a40f4f0fa73aa9634532a98ce54742b95b877a07ffc7c298913c5891ffb0bca87159571056007e2fabdc2b16e039899af5a0b802 0xa24a6e1c5f5880a420cf294e6a1537c9956a3739e4ec98d0f5a0fb0777a1ae8acd0e84e0a69003225d1f28ab54557004372a013066c422027ea3da9b8a4cec1368dee0bcacd62e0821907dba1949e2a00f31432d230a00182015a546782f28544403da897f100332ad4e2c0805b30cbebc282df9ba6f52a8833b807f99a156a8) (l 0xc16d47a185a59390b2b240585b482ba80cb0aca2805551e9615163f429aa02f0a4adda14550158505404e13d479b84e597909aa3b1c26287db12d5eac4a57cb12543cd890ae320dbe4046585720063730a94133a9594a0a807e5328bcaa60434282403e589086900d900ba6244f1b6f565282b3d1932a0041c037c3eec572958 0x50bf68d3f8430ddc48334001789c8a64a982a04e954f95505ff83c2c4c1dd479987659250eaa813c3a28f7f0e6bda072540961c5437f87058c10deb94a1b9449436aa0470d8a810c35a80630d4a80fc34aa36a342a03b0cea042199558432a80d30c8b88a18d4004312a0370c2adba181436385f50c261797620baa80cc2e2da 0x3beeb4b14932fd642a8a898e79fa5127528053052795f550002103269017022ecb454c80e3504ad5a38c427601074d62412cc07901f4afaa800117621007183251ce41a405c168a99a092ea814c33fd809d83efc04162e9964730105157358790f3b1453c53b30335949750594fa51d0deaa7ea5fbec617ed6fda25e5fac64e1 0xf701e56b799321e4ec996184d11e478bdec46c9c741a8c014c1c4cd62820ae8022526e3386cf06d325eb862f149a20503f0c58ad64ee84e3265861ec26883518f23a0a4dc6740ee71d00530713207311ea81bc81ac819c818c817c98ab82aedf9d5a2699a807ffd240b67015c340ae84fcc05c50ddaaacaa02cc589ebb57e182 0x71fb82eaaa2aca106db1acab4aa72e113c3efcca8140dc70552b5c7881ec3f1c317836a5429f8a317fd76d6d6aa07b355d081e4088072f3030798a0abd6913ad5bf550541298a982b2927d552514c02a0289c0380d28fc4b0082a2ebdc164446a0da67d1ab1e46d408a61f860d9e0bb7b1697acc88b40284b15907e77427095a 0x163a9508f20da5541066195ce41cec4f282439d903f9ce49c09950e5ece957076121ca842e464da872f3904e15b230125e010e6e553cca571bc9f538d422b1875ab2aafa8733225e74a9cea680f143f5c602e30580742d6817a6231e2079db661cbc5e1575575451485a8028ec46007e987e7b783ae970da3ab862de3801f961 0xd43ac7a27468d73c43fbc822c7628a47f581241d3c7621e87ca5992ca90438360fe7050230096c004b84c93328bdeb6130a435886cf805df568d44321e768ec5423c123f8c22f875874b1a8e66a87372a9e1ccc897ab8eae28fdf310ab1287470a490a56855b957601b03a196551807ed8087839f8a3190d0aa1eb5a2b627002 0x647e2230211b449430710ab020b71bca3518c061cdcaa7a34e3fec9c0a25681feeae04fab90c8fc44604236892860e215602928d462416b3a44b0885733a4ac2ab2b3810953cf3e4a64a56946be68463fcd09d2132a674aca8ff36749125cf8816823c5db895b403697aabaa5d3b84ab10ed51d5cbac3a58d473394399912f58) (l 0x99ea827c897abaad52b62abb28204136a6b7415a45435504b9d959f23e93a4ced674812892b84a01ac43cf3e4a64a569649402d72b50ad7abb2822225b3856155950a779d212b6892e7c9cc94ad2018673d4111049808990c556155951ffe84bc7f980330b3cf3e4a673252b4b9c839d8a2514b9c90d527547fb93257027d5c8 0x542000131a022d9722b456c0eaec609c1582840002603adae43675a2b607571782301d4d0d6e3389843540147d2145486aff8f3b0216ced1dea014e83fbc3d1664b2a2e379e20d84627c20a74b80009924320ac4367c339da1ff6b8ec7ed84442401c3d3b9ea3f7d9fa9c8cde98aabea400caa78fe308be1d65ffa0a3316ad82 0xbac4a7929b6f592b1483c9d45f3a184442e62acaa9a28763010f26aaa104c5c86ceb407571782310d6b423cb0ec69a11189a5075f2aee08110512fd0f5350a1010075f09ff652230772b61308e9449794aa532f182a9682092415629955c539162f7588782ce56358143a39c2d0f5cf91f49d267683201b75e7c9295e5945701 0x4004a41665816f33d14100c5b4c40b6061d226ca082e2c12a100b55994e2afab28a0804d4652e301d1830a250c775a13809813501cac9e808024cf9e580f34d0a6949c008b953f329410224a25fd2563713d1150005104d482bce413856c4c918092f560092a16b3e309d28128007a688a80284c0028fa44cf8a28ec5a4ac6e2 0x8daa56594b5505953c154aec21114f85040b96fb28c2a32a0aaba808c2c304a71afea7d2946a0a968a72a9f893c152aec2107cb6d876b060f001d9c7da4e1730a21e0ae6a886a51828aed214d3a80b0719eeaa029f2abcae86de2b7ca59a8b429554544aa8e5278230130524562ec4d2558d49234c379a9201672502a9f3a0a0 0xaed2148d10230b0802ab4a27372bc14e59f882fc82ed29b66e63f3213f2cbd5ba0aca8f5811f004a300d4553f95aa52e15c553ed416521a04515aa9c0475750b5fb62a8ea8051c506142c125b0aaf19c6c12c06d62b30a7ea946a2296ea046c081965a123814807a53079e161165acba55595ba5416e008067dac06e12b86095 0xd4c45dcb54502c81144602753f94b952e952451481602ff1ef677ee7341866314fd5fcdb755cf63180412822c06d9ab3ea5f2a658a88ef5202e18970ac5aa7ea2902c1c6e2ab8ea1dbc347b2c8c2526905839d52154094fb5129352b805eaaaea0c002081895fcd36572d4809867f2ed44e4e1a846a9e0827ba14916aa7d296c 0x3c2458c5447e4400eaa3ab9aa1dbc347b2c9af52dd45a1a457839282af14a46b31e018088e2f889e010f03412c018088edaa4dc5f79944c77f03b6c80d973bac089055368af02b28a0819254fd52e4942e504a542c175814a71b5eac5a9a43f56a421568d4138f07e0346c55ac584b46af0a95c02d2f09f802a934880d955530) (l 0xb2a2704b76294034394a35a9eb35594836a550d5ba8520554d1a82c81145ca8b4348af0722bc45d6a2407ca5205d63c030111c5f113c239501354cbdf07c2bd0a1e132c6aa90ae72876f0d1e107b6ca88fa48a962a50b5960105534eaca2a56a161e156eb7754bac0c538db154cb3dd4544405c716a572a024a997be0f7579d4 0xd9c7aa4bd4305cc30d4a2235b30a111695860a68554119c6c1b7aac628068828242a5025677119ca67add001001419e4196024e204e418e1e9cf354b541032cbf98123068e850181507e814aa86a872bb2a25b8603d510231e6a081965fcc09183479a903c3354180040a959217ca7aa0c17300f51615860a685541185fea1ab 0x9784ef1104603754d161ae43290652a28b271da440acc1b0c64d407bb344124ccd231577a78024d46283b99075079732a3a0a541a1a23d656ae142ef887b13fdfa2b4a89a83094d20d706026d525a12b3523cd06020463d5184ae92711732408130540d905ccd00ef070b1e89d146129fc84b7f001dccfd2bba9069b7a180a1 0x60da9c65400370146d18e26088c88d29a0bbd09c529b3cb9ca01be5a145640404f5522e068891150266038201c5f72b2114d69fc282a24bc02a1dec32f87774841eb1c1e11fa2665420622eb97a6595d559827e9bc1b44097e325341b6024e501409980e080828b4ab2405949a468a9a8a6aaad6ab328045294183c0a3c2aa28 0xbed49ca878a884f268956455eb4b152d534805a95075553e500dc45089e332a0b4329481480a40df85df9be1de4c20d213aa930890c1482d4ca83903bf95240bc2ba27520082255710c16a3eea390ff4a9d58a87822ab50720dbf089ffa15059101a3a66a7126c4910c5549d52854a54d235cacf280eaf82b75bd8a0aaca05d 0xa3beaab11205c0a10ec964fa20e6949c008b953f3e1410280ad301a138cf959abef49cf9206e16c5a874754409d810280a25fd64a0417a8b09c94b560aa0f0e761284040712b33f142056316c24fa5a15c5f719d3f500ed2faa87832c4481703913300b3beea04dc36fb20ab12855b031d837e9593502dd72ddab2481992220 0x9d849f4b42b8be4909558521a09600c04476d12aa93717dfc5131dfc173b77d02a9fc258027e1f80d1c6f4906dfe2c4b9020ca09e10052eb0f164f953f508141c500e5344a1601f893c1a0aec2713c3b591c270a0f8045d51a53594d7514f6fd255479ab80aaab40afe2bfaba1bc6b6979d44cf40b08c1851577a997fed42fe6 0xc0d048f270b3ab8de5cef1602aa0a54f0838c9724906df97584ea102da455dbfab414694d659555c07e81b39f893c1a0aec20ed6f004a11c22eb2aa3cd340afeada5e75133e534042c518604e0b3abf414f611853b78dc6f41be06149af42ca7da0fb2ffc10265b50bf9aaaaf5290130cff4d684eea2502ac8b09c94b561e1d5) (l 0x8dbf2eb60b2d09001b0f2620da950cb6556eb2baeae0ac25d806c0e86595292a40dc409da0a6a1464684800dfe64190070f4e80aa0e71b7ed4a865b845712ebac8592c0779882df016555c6f2ffea2502ac8b09c94b561e1d59d849f4b42c86e2f8d04b0061db4e2fbf8a263bf8ac139d58050c5a03c7832d946b22bf84b004f 0x206a832a04b29af6a10aee59e6e9903b1aee0c2b88a8d7b54a0c25951c2a01bc0a6d400ec6402c905565153f520da95759613031aa50612ca8e1500d4959b568401d8c8d0910680aa0cacb2b52a51e260a020648b82a0aa1e5d299faae6021537d57b528c0394acea902a11e03bea6ec107783a1a6d4b2a190f02415481b9075 0xe4d2007682ab28a9fae849a957595d755e13f02152697e5ae2a6fa9c0a051ca8a05902288c086a8d29aaa6b2a80a2902c240aed20bfdd3518e0641464810a9349ee55c54df53814183e6f90406b2b50a290e30bfdea501ddd2caab64521acabdabe6f174b2580eed182de847903f3acabb2a0f3278f20ba291c80e45fe29213d 0x9681f80d1fc258027e1f80d048f4dd416f5915a20b29469e1555040b3ae253e501de52da856cd058ae37a02a5d69fa840afb2beaa161ca538daa56eb7155f153dd35405d011f1c2ad2aacc81941b0520586a9452778102c80a588218281b8bbd0f7483dd36a05d1c2af02acc81941b0520586a94527525409b86df01dcbbda31 0xb1e018088e2f889ea02a78ab1819a9a6507f8749839536fccd51686915e0e4f8abc5291acc780602238be227ac476d901bd4c154a90f0fe2828395439536fda156882ca9e12e4aaae50040d42a7ca03b968488a916454e154058ca0fb2a9ef1a82c8d23049c0345489131e1681f84e01a45e93750f159611a9fc244d598f032d 0x60a2e0ac925373010a9bea011eb512dc3c56486829ea8305cc08546a561829a1550460813e54fd5a8529071b38a17f806902946320e05271012720aa70a830010f72842ab4a37d402240a0c1eb512dd0a15040ad5e8968c16facdfa564d568520c07736dc1a39cae3797fec199aa2d0d22bc1c89c282c95e256bf1203e52902e 0xfc2410153104b3c49500f7b045e142879f4628d25c804820f3678533cacea9e28303eca4b085492cb1f713dfc2aaaa320b53490474b4029e4315a057995024a31604f87c83d6fd3f30d3e42014e79247d4183d6a0969c102f2b425bbba9025389503cb38a01a40a51bf4ac9ad66b42906b5389c05be53415421537d4180087b9 0x1a0a180d251a95860aa82ff90d27040b75166e53f1dd482aa0ca8129c59c500d20528c4e566b42906b53c0c41549c4321d6523d2a0209e079a2a37d4e0559d5205423ce15fcc1800802460d1dee530a142a0817492e0a840d0f78369d45078e60df50cb73f01000852b4154704d02d809686fafc5c6288c2c05a939806907a33))
(n (l 0x814a41057292a9fa82068143d3a5449e0454292110f1a10d453d94855551a535952057ad42361825bb20a03b9aaad42a06a4e1c6db2bf4a17fb26a6dba04025c5cc5872abdaa0aa4e2190eb2a04a4d223d2a0209e079a2a37d5675481425f381508f38550a0082a08121503688298d0524d03c730b9aa107230e020855992749 0xf7c409492b0a4654035a5d205061031eb57754a86b5855b12dc0a588218281b8ada2de9e31dc44e294d4954154e157814180087b94a204dc36f80eeb5a06107ab1484fd5a43aca59041a3a421edf85e6dfc5cb168cb7c65abbe210b388b284741150a480d422378086ace294800d1a5359520581829a61825bacc81941b1d754 0x89998f41d0c7c63b8a534155d6575d576506d10a84a2f05d167e36610a93488446fa9c0ab8aad2e70a905b3fbe0c0043dca06241938c20e9089548a2c5ee299ad223e07abf88380404f4b33c2025dc07e899b4ca82abb0296995e4535a447dfc28c82d434734c022eca6b2b18ad02e60b2f5bc04a20895068688a43975528c20 0xde1c2c3e0574056c81bf8a0d23d101571fe837768878a46ad584ea81805ede5517a74932401dd962a4488b52441c4b43047e138ac851ad4f9413957d55badf1512dc1545d6102b50a719507e9593573953f500dc5536dcd65938010101a631f861ca806b0e7ecb2af6ac6a87af2123350a14108f908d9d551bb66e2a11736890 0x53f84b1581a2c20e2018a4c224e48165717c12d9a93a822658b7e1ac08a0095c3f8bbe272d8ae9488e42d15ac815bf1037f143d985a38c9454862b3ea34037702be72b8295de504ace2832f32445d5a4a528256970d3c4303007f7794e089d481c0c2d0c90077488cf2905f4deb495df1a39517ad64559d5823f2b22127075b8 0x16855a20b2a78555509b84df48b4266a00058ca52a15b20cecb076a20c602be425e7190163218a7932c2666a7aaaaa32442b87f17474340d6308348672f7c35880208ab816867290290146b103d292062d08144724b140af9de484ad556a52a07ee56d105951177f143db83d985a38c9454862b3ea9778d00ddd0ef82960959c 0xde480c078a88d1a87bf20420c6860b512b51c811d3110a9e6488bb44a1eec42a378b50720a0af32348f2a8ab0301103afa4dc5f529569700bca8854f3259156751f8e37ba488359e549d290a8574a934b481a445a85a1823f09c146b53a70aeb2a80a0813c5b4d5c68e909f9fc54276031be1022b4984026180a0ab512c51c81 0x9404d3950c81f1c84257fc28dba587c3786851c69ba4ab0d6e0a9428a2df35f284e25dd4e550183216b57014a4030942579d3487655b955ad03083d58a4282aec29b0adc284468d41208083b88398b25a629bf6a41bc28fba0adea8fc6f94505a6845a9c6a1cab48a371c850c6f12c5101044ce5405038b4c442a799209e88b) (l 0x41ed21115501fc2265034817e390553465d699625ec1302d60a55b155203f0a8290bf56ff2e05806d2280d50a79bac2557397b35094837851f7e95c657616744b0aac4a5fbd9589bb28533ca299061857155d801670c877d4e750797417f574b3a55c459cd276a1429ccabeaaf4be5072070e7570940416c44150a58e156cc44 0x42062a3d6e984ca8d790c028411d2d00a791556a55024a31604f87c8fd034f9080539d0aa9078271c6f44c937d17f35895d2c034a54a803001fc4469a982222b8de91a9bea5218649c9d1252a17fb461f2c237ac6ec2896ee32907f145817e9e232f170ad4df8390b2802d31376a196f73860fe1ab542a602de351d3c68ebf94 0x5b0138254d30100300210871d0a9c01e0fdb74bc0b00d29501fc433a2210671bc181505214a428ea499485080fe94a8a462d1816b305485ba8d96487cb08deb1bb0a2aa6fd5c6f040d8aa06a4e1c617fbeea9968b5ea82abb0716bd5e4535a447dfc28c8515e65b80010df55fd51555b120494648444877777c48ac292255a5e 0xf242787af35cb17bbbea096c57eac5947a287c3a9406535f94f18856c6d7894211e023e0a0d50e556b955a708e9c90941dfc87ac8e96d4f423c909e1ebcd72c5eed8afd58b28f4574b0f875280c82d5df57814d752c00527c01438562f734c9300819ed5afea6faa157211e1901fc8458e85078031d2c03a6b4a5430228a1f0c 0xee50f9e71944b700b62bf567a287c3a9772c1d481a874b1ddeb3206506c0b06a79093039ea429ee9a43beaf02c85a302d651d54850b094aa11e08129594ce5a312dea369bcb4605aca3aa90a161295ba8ea1c6f80db1514810a84671b66accab8ca420c1f2c237ac6ec285fec1e0672ab6882878c7714a687aa1eb23a5b53d08 0xf215b943e981a42ba206640e065069017301571fe837711948d4cb3562442d0b5393a8be4961715d3d034c0b349951ff56eb7ed49551d153ac8857c25b826a4a944a2ac0324e224e07e39eaa1ab8ea0180d59a56c94e314c9359ae4a41b8ca398c0ba94d0f56a840fcefabc0a1904afea422ce32945826191f756b9508fb0a65 0x8d4114800d27538d52d568c23688ed242c66187128a414e0656754722bc98ff59c481559c53580610041e05b534b58a512d2911c85a3bc95ac81538a3587140d33267dc8571d604566d4844b7296848841ac05dda5a548c33ae2aa22bca9e050fae2c8a5282002b61f0910b4005b7796fc40e0655b90f8d585a002dab4b7c06e 0x346b38143b38f15022a9caa7a860b99750a2446023d2b0c14d3a808c5359af0a41b98ae37a26e6ab70a05fc12a71b74ad028a70fa8c44e4f92a78dcad08261ee88c5642c252a72aa5eafd29c7042b3ea11b447691c8a290d2274a0d2a16f39e855dbbc8bcdb5aa85ad96ad1966290b395a49bae5071108a96842202607c3dd11) (l 0x5ec07f831442ad244a07eae10050628ae8ff440bc1dfdab09d59522e41ba858aba6c7e4b6aa1772173387e1f7c9f7a4402f636953c54f553e5348425ce1ab66a0e2c5ef94283149096e09a9eb02a80649b75baaaa4ac02ae6297ee05dc712e649e45541410360a03bc81f80ccd07db07d30173005b7451c4b9404b7de8f124c1 0x50d3c84da8001636583b5290aa9c745954e201683db94548e2a5de3415ff099434f02fe5cb43bde444cf844b02afcf276418ad9a8c0a512030193588020f1c9b66a113a78a2d0de5205202938fa8ee4265648b2aef80b162e4b62ee4a24057ce323c99622e41edc1ecc2d1c64a2a4bbd321a7b959089e44ad2933fbe11c5e788 0x8a82a9eb219483995305b70613482008b0c205640d0a4688427c85fc1f5cb9a9644f15e94d9a8b4379481480a4e3c3df80c204860302a45b15289108923a620711088723ca95e044feb57dc99f2eb6215692b4a81fa2502f32aa0a0814c5b4c68018600302ad8a512a00426c058ca42a17b07e310674745954954340e2016826 0x10c1975d82eb2a17bb213d9652d61fac81a65a38a2a29d527802d418a11787e76501492b4a81fa5c80e5578a523598f00c044717cc5765907883152c018088eda1a01bb97cab06e5b15ca0292265c3058155bae0150b163a14696d552544b7048edb04d4f500dd55ecb2fddcd57315b85719d83c0d405251445404bc27788809 0xd220e8bac4004ac43314d137494b381a00a1f0032a021891543190e23140a8e92a18b67080a00c6294a8184060e01293527e8eb280791d0ec41353954f50b0982dd47501428a5da3ce8d20309a4278a98285805976c0452a0aa72a9ea493820009cab01a06852050b156590e26f2a1871a405d278a1903955e6148d62652e411 0x12896f1d1f636eb6025a3e404b4d95ea41927612eb5244c20fde3408516af431e0f8030020063a0f654dd5e4514950730b527298da581132c8e8855805993251108c1215543d88320800429c025d971635d4516c3d009e5c5bd384b514c801e4e708518084003c16a469c9c28228e9700c0f42101c1f4e58d02de822c1045258 0x1e61cabc0b3146bea2d3c5060d1a1bb1b7e08544c4b77655eb502fdc6728a19b11bf12ca80e65948bb0ad8a8a6d98ad5ce24ca0dec3003c432e7c842dcf42a76b4d62162b6feac3fb8b810b339c00886ad607c0546d891e159d6a864cd03805b5db6397995395a6b10ba081fcc696b439a18886055414b6203c290af06408b70 0xe55e05785418414a8d7cec73139a9c25bb082a57fe3a5c03c95c25bb082a8e9700f21e4ade2e5eb314253782a0d0d114a32eaa8e8494d948a519411474b80e915cf5694a5634b0a00d03f4d562ff3891910cfb385a420284aa649428548b2176009401925599744440ed0a4866d5222801c8bfe420f5c74e4e3295627a931566) (l 0xf696270c16f90cf15188c5b58d2c2858dc35a0ea1f169700d3c57a16d3423c18414b17fc06430cc628368445d3910bf21b32a9fa9a0190f2be4a39435e0a16802ccba224356434e60b20d4854e9c80a715f6d722838c0387989ea2ff1492de922546572e07d74443d5621411c24191704956868cb31d308541e507d481d8d770 0x86ecb3ba21e311ff681f8b4922588114082e903819b50a7a2807b3c94521d6c2ca1295f19a2a03b84525b0b7a12997070221e431c96791840b0af6912a3cab96049c830f40266a02a7d014d3580c3e144a0fd72a02290ac81b4428c0f289956c21b73a5ade84a65c1c0431c967a21e15ed1550ebe13fc79d9181ef64220fb65d 0x36b9dd2d847544a2f1b14921db41dfead10f66921bf8a2ca41d43e1f0a6cf850f28c72bb8a08f3f54820321e57c95ce12c990695b8489e28498a258e86fc6f2801d4adbfea89e45640e122d93b20376c500c4d1ac005c5371e0990a732050939c80b62806268d6002e29b8f0e3608b65f202084207f607d02de89b24a19cd956 0xe22a21b43f7f561ffc36fa0ea1f1c553f559557055fb5c0c9b4b6a06d31eba72217e1677e5122591d2da9e8511213c6bda82e87ec3ff86df16510c320eac6287c3f5595570540643caf9294883fba27f1cc640493146d540ad305a6b880030336494f254f1418414a847a1c31097005f8c0ff6030e57de775e512257f9110306 0x1a3437636fc10a25ba1460156af8715d95068f5a8244a741d43e0069e2bd2ab944df955c8862ffecbacd84520c0bf138200c912be4a432d8aa649522520b6472100643967c944a2d89dd486871cd73ca38481f50f8e6414f46a280e2b9e9129349427e2b24a9e2bb2a7c2a11e7d2cf0a2ff0c9052fe66300a87cf3d6aeca896e 0x963516f837b1595d551d103fa48f593fb0dde42014e433d9a2eb5250b31a3b95024e424210c8c0053c982cf80bbc185a5a324e07512dc12ea29da92e970144de849ad5503cd052a02292c6822873daaa6f1407bb344101dd6a3b95234c15a87f001f6c0f2e668295068688a4f0ac8052a9d9bb05b41bf9dca016d0377e95160c 0x4bde8435daaa461cc44116d0eba2650201dec32f82de84a02e621a60791dca51083991554e0816293926963481f90df5045bd170d5939c079065b621d314c933511962d70094a886db760b6837fefd18e93051779dcaba1b570436016e3a14a9e142da7894f295014a81e079f1e2a7941818e525ef421aed55230e434c772926 0x877c31f90e726510d87ff0dbee228250750f87eaee5b0781817703699157c149343b642d1e85b1e512250785e6c01db18a7daa645940326e449a020c8a9dca5f208805be00b7a9e52d85400f2a080f00c5a2773ed4ee5289c016a5a08b6083d93698e080710e3790804f813e00b7a9e55045c910e3170221e423c54f283031ca) (l 0x14878c0c6c0e01879143e365856a2569baad2e6980c008081b28140d0a4040d140d1e8a2915cf2a562ff0c4e2112bca220261e6a81618d10937482baf207cfc3063615aa88b042946a521e455a5d130bfc02f02806b0e7e05f830a29ba5c2566541a5101618bdc556ad4134d06d540155457054a8500140a38133d0b601e1f6a 0x578b0ea0daa8aa01559502508878869414206a063c290f45388c5e3c40555550882915cf03054ac5febda9648214a35c0c3fb8d2d0c473a81482a21e70100608428b84697904402957c8f8860782487b7b0401c0ccf451cd358fca43bd3d2060116e09512ddd5597a6f948a59821c1db1e347ba0af79565413346523cd487596 0xa0146d5b34202898aabac24a5fba7cb6e08a56881c2c92a99a8f1f45c8de05eb3668f25261109c098aaba8182fde2ff8294a414aae52a26f3287c6cb101618bdc750b554650bfde250714035873f6b540bf0490f3336ae22864537cc5eb73a01b609ee43d61e7e28b4b94ea562945854ad61b5a68392ee6b2024530b148799c3 0x94824e16bf3dd40e1380f117ee6800c005b1aac3ac5fe6980c00805dc792e649605040e0280ef207e033341f4c05cc016dd14792e5012df7a21f346eae21813e5ba8081f45529c35f8d65467c9304dd84782a66bda1eea7d2b0c16d5d40a40e14231d90fca42543de0fbe4fbd22258a52a871533562d52f53ad47354802cabb4 0xacdda8c42a2c0b3b376640590792831b06762d2baa96149b2ac8701407bb344101dd6a3c95234d17c06f48b7e7a4116c34f42854133465282d49ff060d1b1cbdb04b761144ac1a2d5e519f4a271e650f8d96202c317b8ea16ab0eab5f8043c45fb8300e364a505ea1828107ad7207656760fbf012a202acc0a142450f553e53e 0x5d42d52fdcb234705294aa156d83c0e4d41508599663368180daf033b43f64cd422782f50c1462c085bc87c7b903109d94100a012a20284aa142844a1ea898a9f2bb4a1527a36c9e51e4ac71236a1cf1418338549605043212d33e1f20f5fe60ff83068e0b512de3a3ec70165a025ba0841524b2a099a32927ea4ba5c087dc43 0xf4e166b00281c40a064c5f6c6e7261bbb05ccc59945453da21ee0cf66b3644c6818b5c40a896102171330cb051a54e340f6a0751a105a86ee25389878d5bae1558615227806c082ab3a339019b385bacf30b9a59d0d8032e0326363f64080f29aaae242ea2a060186d5b2577d5d2520f615887fc01280ca022870bc116550355 0xc38d0263d3388f22bcab0e288ab8700d1804dcf8a2c4fabbe7869705a1eabb2088395ac81480a7915e35ef93ea9f10b43d14f64885ca2a51d01930d0889511d97bbd4de3586954281088180cf91099025f891079105910387df2ff6b9eae9543d8440615f6b7087fa2151a0c0087d9ff59ed2cca204d3300cd9543d815119cb4) (l 0x5eb296e56066010a6003da4e7fb831aac998075d494035e3295810d4c03584c32a2236a808138173112aa6a3918c564df4268f30d9cfcaa00eebdf1a85066a0c04069cc61ec406ac361ae4eb06e292a654c1602ed3181a7221f2f7b891512daf5b10364436350b56205d6f30c770067dec508b0b5e7649ceab4f41a9c21201bf 0x56f574eb89ae4383c0152006dceb0d7488bc361ae5bf00206dc5db985ac0be04d02fe91aa2f7c70b855576d04844560366c29eaa1b9152845e444c443d056f9a95852522276b6b0a0485f8ba27c9ec12151233073d4203443348973629fd1c41fa62216b79ad2c3010a2652c5c94300651d7486a035ed617ec98c3e836807fb0 0xf53d889152111f09dea42663ca888d841987b99ed420bcf4a54dc33481819730260222e36d5340506cc41198c3e83689819c2d4a0e4c6bc87213282431803567b104699c0448415b5a400f986209c88cc208cc6040f9f41b444807fbd80b8b4a82659167542002ef5d4037958c79156af022018741fd7142ad6a001bf510b5b9 0xa02ca4dc3caaeaa9e45672625bac0aafad559a48c87ca86ad7d280a3916c52b10b22af5d4af108044031fd6aeae8522e163a8aaffababa1030916216253ad4ab9291232dcb250220183c8ac12dce2c7e59c27515ef4b92e0502802fe504415160581bb226efa8b3f15abb4a718c717fbdc9e2544b84a04fc4cab8ac05837b95e 0x745b0a5cd7e6ae833da929541583714c26e22e51a0c0358443ec06fd09a9ac57555c51c9a18315dad8f5600aeae87605cf0895b5444d7e98a3c58ed671589b5eaea2bc8ab52b466d7b75c46a037b8af995ad62ff8ad5c258a15dc51494e312dc893b7e1b850156c55f364f2446e137f22cbabd2972522465b96180a88a2406ec 0x5d145453da21ee0cf66b26340c5ae2e544b0810b899865828d2a71a07b50aa8d08654377413c4a77c54de1b4e510814193c4476d3d01883e5350d61c5038b940c98bed8dce4c37760b2794000e1889783e5351625369b226316b8b9512c2042e2661960a34a9c681ed42aa3421950ddc1ac4a700f6260d2f8a819f2042ff7331 0xe5816616690f2210088062724e8293550971ec2243511ec5a8d7aba8a0e203863684f0f007c88998fd401ee7c4068c1a6dec2a84b933040990201c7223f07bf2e8a05bc6a3a09e20dc0629a86b1032ca8c945305c68bb564f28001c3112f07ca6a2c4a6d26316b8b9512c2042e2661960a34a9c681ed42aa3421950ddc1ad68f 0x346297624035cefaac0ce041f9ca5cf05ad6e094e0378a71365d56a518e26b52be2a6b34753515c45cbb30954a3089b92e52866018a946a514a9927e4cec0e595f54486d8dc570819816058854d23caaeaab60b190f9402c885b5a5fb2630fa0da2eaa8964ca10761b07806e4ca840d8e482b519551c8c9818a4957155b554d0) (l 0xaeac98108e5cd0468c3108604568538f2cb5f76207c0e25755126c803fcb23c8aea280ded7a8473315a80070956a58bfd725039e22867919502f56a02cae6ca18104a6a25a9290a8e8d150f4c72bbeab02d467020fce521d7644fcbaa5b8253913b25c8602a25a93a20ca2474a40c50a8e8d168050fa0f3c24318bb1a82b43d2 0xd331125823f2c8f4a54dc33407f8a4a71c40b69c56a001c2510b57dc0e788a19e46540bd45950710c082574d40e9850f5a8453c20cc452c54f81a307fb8d5082f3d299c6c8899f4b80900f95c56a001c25019d605349190f94a350154248a971301ec071224d90ea281fea72830706ba228ed5d019f2a8408f607e5841dac1c4 0xb3ca1929b46315e078b9f434aa4a1e06615938c540f5050790223a046956c57dd48af824224f0dc8c56175758456cf806c4c793008d84cf3393aa8d02626352a20f4e54fc8ab8563c6a09abea591d4565d442454c7020e565b149e4042c15826591e3574d40e9850f33946a9e94ce36444cf824f6224548447c277bda9eb4446 0x65165423899409fb70d118621ab17fa5c338a9a081df2830c885c45a6a11501a84b42237804c18116291c290a92a1caac2c46ad10534c320314150d512dd0f52192069d40a414beaaf129b6f18ab90b222ae5839796a217aab9ab251a54714c25b4e30571d512b998060711ab4a0425859f63d4355a78894ca92137317dd637a 0x2907172bc4b112896e520bd50c943457715fe5cc8068c458c898c9528e57855dd56b40c20f560b04979a45d93b43388428004397520169824c225f2047c03f208d16401bcc3339b6168500022a025e13bc26088238bc2aeea52243690f3a030e57dd585365e16142a04bc277c16a2217855b54a4487fda4395585d0a25b14e9e 0x2652195ba4a6a125fcac25da98a6610ca899cdd223d4307bf129049557e4941594c55991841b7501bd564910d15ac080a85bb8d14125050092137dd7316498e2a442a68ad147556f55917302945897040a4348872a98a191c5443717a6a11501a84b42237811c43550f5098301860a68864291a20a0a1103117f9c6fd2986ad0 0xca1baa26b49ea9439480d98680dc29573c4ce34589d608553948b39d640520b504d3654dd4e2e72cbe52fd430f8a15bd44704a755bc617008155aa2afd016f0f8d97d96d0aabcadba92eb619dcacc79646d15bb585838adc5ad0a22a11086aa1ea131860a4688f98056f52fdc7853380020e5d4a1ca81a148018bdeb2d785b4e 0x544f6b6242b04f613113f88b7980334a26092730089ed3187eb26601839116b270ee0f94000d5d5bce3758a95125039142d88328b990c44ee44e618087302064028173a9e8ca04c0284a213049387a752088d55c522d644de68962850816ae85c4caab55b0051d0d04cd546ae8e555f8dc2bbaa2aed03037e133e1d58714d62c) (l 0x5e3099ea16310ce16689a81c565765405fd71a03ae985334a9b3314603782d8835d867e09ecc1d90cf06bb9511806694c0d840130493af8c901fac998e0959546038032644b884300eb90e2c08ca22835028a8427212843022de3029db040f128f189c80a181b130493d2089144cf2df68732201400d16022e63c1084f4c299a 0xaa2971b7e257814994bf78492600320ae8076c6a3c750626c088301115b19430111034d80a7622102445ed13283fe5becb0198a82422102445ec6511498d40450ae0e5152930a2654e1c862bea251e39492b4a45dc8a3c8a2c3000d42207adddc450e3c101e810571ab11f306e26710ad0c098eb2c454cc513e01b13189ca0c0 0x1a152b68841a5fda96ac0ada7516101e308532dca263540408b54307a11380b59b54ae2fd5581df2a0a45fc6e05614e9ee4f92813efaaaacb172c6ca5404f539917bbfeaa6a33d6834bf0732656c62900c069283c2ccda542cfc7ca0a0b2426fbae62cc325a24c7b57ce4241b54a4a2a4aa93aaf2a1e287caf32e8716ac78b17 0xacd006dceb2d6d017b04882b411e9422a308570dc2955068584b02f81340bfa185911301b70dcd916b6b0a0b58485b9056823ff5ad5b4ea4d38d803ce68bd990670fa091402671406bb63451a469f327ad14f9ca56206e15cd912656e68716abcaa4d3ac56e5cc0460c8a6d1e2c5ea39a70e87a0b76601336755c9465173cd04 0x342a77d560210215c07ac202918f119333aacfa910f21e915d868180097e4cdc94616d15b80f588c7915988205302084cd06501f7210ada9c0257934e69626a87eb002a1e8681804cdb846533401467d670236faa02045aa183815900b2deb4a2c4118b0dc29534eab140e24522a6455e455620368a9c166c6e11873409605b3 0xc5262eae8dc5f1cc70d8c0266dc232817dc2d10f507145e5028cface0248f710a53b042f8322908b0383e6e1c31f2912b0d06005619f50cf606fced7b0a358b6aad8afa2bc8a9c3960608140714f221008806293717c4c6a80808afc183c5ab1e2c5eb1b2d088e6012e26ac54a0d0e624510b61b0079db321cd7367573421e88 0x7349f2a7aa092f89821bc0668c2b9eb17b878a1f2b7ab022c24b16ac78b17a89eab12c1aaada9b7e87a8b445867b881a14a0325022018717c5acc3a190ac29d3e4b292842a7af2c0f8b00fb49e86e44aa2d043190f51b1150ae099fe9ba5105248950627806e0d89951329723901c564ad8ab5aaa7816616950f2210088e800 0xdad0e0368e24645aba151044c124e4204450c8053e00bcbe460401bc5666607bc3d68824253c49d45519881cd5667ba0497c46f0d52c5aadc2b9ca05685619a30a8d2b8beab289eb17bbfeb480563e4a210c8f6af9f868c29e68ba81c6a1484088a05256d29a979720d7140b81e260c8037bc4200213487c802099ae668b1c62))
(n (l 0x2458a8216c36203a1d37885552326a15500884086769810d44d5805424442285421a89aa41249c0a60443d22cf33ea6013380cca7786e14079a04cf17d42efcd51f09d44b181ff3e00a234a41fc73093173e2d58b9403a4c06f5895b8502b0cc097bcc800847c123401d7821cca0de23ac109a61345402459622cea152d5be09 0x14e68c9574fc1360bbeb9894f0843022de3028cfa881e49cd85389a1f8366223c20940a3605043583e1893a0c5cf10840131422249ca0625b50ad18a4e01860ef52ce63c58bd60d5f0c4f501bcf356d5185025d1750300722d58415625717c8bfb4842b0a74f727c97bc084469002dd87c17047517f88c420aa3046c399418e6 0xbbc9099b3aa11758b9f84218177886f2aeb785aeb304be3245086c0ee1d651045aeda1548ae82004a0c436b5795180e0b222ae8702b4f421dc360758201e251055d64433122d311970069823dc707c7e592c4e1c52a267886f2a98649b02214e68c9574fc136094f08116f185df40a8397ac0955858bbeb6230099844639b022 0x21ace96360400941889620c919a3aa8f2a22916f8b9779d6285d956f0579443780bfbc04075c6a2d75a925f1923684205d4408cdba2ddc468a119ca6c0887afdb501eba22db1a8a20f52e8b7711a2846729b0221e465c9cb880128310daf22230f0101d72bca6a0704f521c0ad3a589c38a544cf10de5530c9810c06f05b106 0x151265a2ef338a077faa86e26712aac080fd88d9b1a66412d116364c1b0f804411af69ab5c446ac8baceb024002fa321108b9c07dceb35c4f8117180f9885773d4c68185e35e63104cfa18041c19a11006493926470024469dec05cf50b33859b88a468c467c13267d440bb684eb0265d16ee284360007c800873510065c93e1 0x4d815035032b2a50ee93f5718250620c6a8eaa3ca90af8627a8a5e12af60732839492bca45dc1bbc8bedb2a1b931a8954d4452a19040654cce4722090082237e23761f364cc1221dc8bdc722579708180a07fc28786db239192845ee045e6028cfa8adb103ee34361774a1d4c12966ca11b3a236e1716a08c1d81aaee115f048 0x970d830f673117f872fa11406952f001033788ce0aaae22c5ab1e2c5eb082c1cab12866187ab8a552f08a82d204090f591c71a62b0a74f727c968844708f40121293606a047a2a52a0e10250dac05995e51108c292f2211c311e9340e06cd5a730153429c5795b37e0542238253c2045ee078c2ef5cb4d850312c030c1c4ac8f 0x9069581db21ea7c2029d60391b9330099b708ca00fb33aab9814e491ee214a76085f064521160707fd3b887302009861d6205839433249e10506b411288be30038b5512517aac4a04b81070a081059185a7c48c1c8c0dd602ef040e23961b8120c4540e8602689642821f3e10d2b2807d86e73c43d62a7a6210c6d7c48b11a81) (l 0x63827f8ae22ce8c406682a149e8360b2ad084e111a06c5d88cdb654756285041e10fe0081db156918b92d51a278087b0040ed8f8487a9247b885276bf4d1898daf461e2ad04e802f10422344d01562efbb590bb2149ee5004415b7f18b6097762c2c93b89cf00a60407d20aa28486293c98b25ace29c2c32346037a10a7812c9 0xd47468a31c65d84755b858a14e2412a463613d226aa4007444204c20dd3da64100043faba3d02ad116e9a184523d016f1a8fb4a23a6110644168958227a04f280456bbc11cf402a95bea8a0a50513202ab700043faba3d02794022b5de08e7a0154ade025641000109aba3d010ced511b5e887807b16945090d0471310844697 0x90c335e52b9efdaca2a21821f67057dd3c50c9132c48a9daa62b26280de9ca9408d15c158715b656fd442490af5ae6423ae5d93b4da9021b228a5c01042531c46d52348973802174ac6d91003e392a962a5ead9620ab08a72201fe03b6222c0305f51f461eb15853a7c95785c20ac455aa91a22110e106e70b22fc4c42100b78 0x384ae02c464da06d2da844384199b951676224c9e2bbc105ef2bb0c8411ef11eb3b4da92288564f928c8d5ab28a089cb605f47c05e5710363540df69d284c90952e28b4090d8cb2d1489075cdf14053a2a88f388f19985044e209330a477c088c09207c01723b60f3d18f841ff4b111e0990bc9094cb2d149f14053e74210522 0x3ea177cc72ca8e686215148fb8083acb340a8a47cc03052aba8e5814eba2889b0107592eab9a0893b7e1b8cd105755682385deaba8a583543113c845db5cac4ad447f161f5260e2fd0c9f5504560002aa9500c1d80504d94562140430abb94b54bf786160456d564654ce4458dd462810154fe9ad55b5438a8c9c92aa3230897 0x44f96ac11982a1c4acc2c1b6b465accc0edb758104406208242cbe0024969547d5c5f24c6304e33529d00800833bbeeafb28a4e9a2beaafc2d0409f4656151444d8083ac8e05ada1cb0919a3664d16bb2b5ca7024e10e5848cd1b32045e5d54246b6b664d17bf1b27020e5682b411d835fb513caa23d8afe2abee2aab12ae3ac 0x32d120302330a3b23fe197d915466ee010b2f8071110490aa3ea847989b5581b2e289ba8a5952086215f7440bd2538aba90c0181b1f248fa845cf8049278a5025950bbdc5f46661146553e76499ab10a23ec8b723ee113e465e4313de88fd8545821733020880c40a8a47cc03052aba8e5950eb08425a542ef6283ba889b2188 0xcb89f08aaacc124d8abc6116e2fcb801fe9f0b9a40a430ca583d4dbf7eb0bbd14ddf5b10b61e2580001120af66293860e302dad3e48366d8b6d4a828c42f255d57a4a70027b8a269e29409654d9fe00c8a8846a925ac3ea411bf57055c257b95915209c027c08a7244a302dad3e489b4a8119db6c5b52459700668c82810113e) (l 0x64970c70a652b1b6167e4da6392e090b811184200bb36a0411548fa91e711e3233f102e040bb4484cf9a388847d00851d920f32aa4c3e98020f9a66d4111b02011fb82111e2102f22917c00ce764ae7ede85ada12b3827ca1f0a02f289058362bef59b62ae2f8640a08ab2e6912f584212e62f2075120751a96b5b727c906c10 0xeae0aa54ae12b88b142d1e891184599695469e2b5410a7c2438caad1c84539d45b7a6ffc85d8243215a34b244b712f3468e243e115e457608fc4211a188f78194ed36a4b6011d85e57116b40a6e8d40ea06b569c14dad6810d8903808f4553e4914408dc085c486cae78105a560e58c8cbaad83e02f2b880ea23ae769b524516 0x6d31c970485c088c21207d3c593d40174f548ed83cf425024b79804d149785442cdd6d8865d922b06c6a88d8ccba8509784096696e232faf29fe57b9410f9b95116e73942cf00ed8a88448ac1b1975cdd050978409116e048e46be46b60492272f08c5d9def719fd39ca9faf1583be618e657208ca8b0faa357089e8d4c237b7 0x28919b0ac127811ba7f5990242ba99a4b8ce1b8a0b99ba391048317677be6496d2ec9da2f4a91b6c7256c34377a377037e99a8e590c36fc3e54cdc1180030d8e72ca0a58257dd4362161f547d52056f1212b8be177c060204ac5c572d732237308c334ce22fc8dbc8dac57a46ce1176543c3e122f011ee92a68a412044e23be2 0xb4f3fa8b8195752387024767047060f94428d8482c1b36c458248155f745518bb5ff60411f56f1d9ca0a59ae6fd6a1b8bf7d6c42b14dbd015b780cc082baa8fa82719a81419dc4678465b6f4228c963ad2b780b04c429c08cb519dc12190ac72f72448ec287a44bd60331dd56b448dc8dfdb717a546f6118e1f06a3d3b445d16 0x4490b4a4300e09567d51cd91cb88248e4c75613a0f8e601680124b7060fa5b158b52406a41124770ce88490921808238f10456142fb85a00c45d49216081d42ef5d540250c9f5500008acc32b12a02228560958a5e0815ede9da0529695dc9244a19de01dd68f448fc487c48cd856b60127811b85e48e2cb5a053746a075035a 0xb324ea3d11dd916de95bd0476ea4908e722887a08d752292b75d923b308f34587a023bc22cc23ac090c9d11d79184db7e3a87a125708e723ab08e308df029bdcd228a9140a6c46f91d3980da3a3195bd01cf695fa4ea494ce27c26a19a39f54811b6249e1e8235c13a94144698073907456aa255747a095fea2941566d628140 0x54bd82c0e0f85c54960249c1892ee7ac4ea177986398c60e51fd40c54492944ae45562559155a7c5e5607668b80867159058bd58d5fc97ee3993163f538b07023d13a44eb4a25c15785451e2d124822367c285562934b3a477e7791f2835a76aed284c943511ee663c8479c157c518db0a01bedaa256b05ab94aa12a74b2aa88) (l 0x89082b6b4801f62d75d4f6047d82e2eca5822ac05daeaa31749a10088e800c026e2fc94b22ab12ac8a98625730a9658e7d185de0435f4c5aa1a95f51c9aea018bb296018ba4d08494a177818188feae2b80400008acc4ab22a183b05b4a84908c18083aca4c084723ca2d043182423cace05a6dc24b65cd0dea00fa23b5507ea 0x5c54023feb13a8c633ba4ca0715f7129272bc7252b8bf062a56a000040dcafd6fb285de183a545f149201836d539404042fa4c084723ca2d043182423cace05a6dc24b65cd0dea00f819f204228e1f91ae9dad1e1954038952be2bd82c101abe6ae0f85c54960249c1892ee72c1ca3fac98d790e426504863006acf6208d3380 0xfde498c8f5c727ae2b4aa1753cea724fa20a04c249d43616c4ed5ce0047fd4cf52a16ea91e984450491e78c95ba20f7c2823cb19eaa12a3c71b7ee16b99403090c2610061b22758a14ee1852755c5508fb0c92f851f45f615391c60f623eca0773d206117e100976cd905350150062bea430984afaa9e82600c645492738d7d0 0x8800c0cee95a9e6070c4014010e2f800149d3a15087a254a0d74920a53fcb002edc8935a924499c3d1a41f2918dedc81ac46f8a849d07a254a22acb9a3f375870d066497c28fa2fb0a9d5cf025e2855c55084116c828e8f7a7d31cb57d5915eb08425ad5715891627518e0319dc7f547dedd123eb23e72e7002a3e323df23db1 0x2b3eab605f47c2ba0253167e2004a0c436b6f52be95443c6d6d590511c3ad23047ee6692b1881dc2d8381b364158655cb569e32d4654187a0a007c00d2755c55265beb939508f9256ff5d9c18a04b88ff6ec8d42f68615970923a905c40400941851a81c1f415a70a8c8aaac2e54484041715208fe2bfcaffa926698c609c76a 0x9da9047f15ff58016974241c238c240d46addd0ba9e741b19f55b07c04a0c4905274c751d0b1c448ba0e84411c00d48091802bb9b12b1884aab4ba1c0ad39d4a414cd1c158ea3a1638891711001a9012301c023a9b0c42202a0aa02a76a6dfe3c91fda9641a2c9c3a8aaa329400f801a50ac829b3e0422850a8042843b86c0cf 0xe09d0867342ad1a91ff12ee04042d71135521c247913d2cc74c54585551afb891022822485a54ca90d715b0d08fe2b64164a59254c4014011072f6604bc1aa3fa894e20fa212160a030a0d8cc2c50a23fdbb2350bda18565c14854021999c5d30812bb8808003de1e55b30eee2d88315624eab8aa204995fe50e368478ba8484 0x16c231b6907ca08b09b480e0476b8849ac3d014d9f2893181ac333b36ad3864084b8b142bd0640900d3c1e85128f84220c4f1b6f1226121ea008fab6fe8710b47a01e5a8a67d59d5020244c243d4011f53b90ca8913090f50047d4f348a2d87a106f1f5680079012eef0d73d3e0e12c9a7443c0bd8cbe24bc07400937985547f) (l 0x28310dad11496a8d7b505c28386aef147510b7095cb5031102a88a0ef88451978ad3c595d4a01277345e2ea03fcf3038e2f812ee4aa64b06ab98a3d13a254b14285297152c9127335ce18904de9b14249d109218939b86706d7039da40f0fbe0433338b661599531088091704bed8b04b618101ef6e68823f8aff2c00a902c3d 0x486dba59f010025062025dc0be8400944b56785196052c8aa0b828ee31589d46578a142a05ca10ee1b033cacfa8be9e82d88cb3e02004a22db3d0907cd98caa3f2a60ae3ab84ae5ade621a11ea229b3f61952893d81c062f6f0a4c3b82506483624fe0c8f3206d05c96d504f2a503824f604ce2c65f0b36905c87048baba0801 0xe12b96a847891f0508283544b5462446a3ac4eb142a1cde14987704a0c49fcf3206d05c96d440f0b3602a16f688a88c947848db794a0a8d7b505c400941882c6db386b4c15c7583d5c2572d40c440a216847bacbc560ef8e65722a1035a288131160c28a140c394af5c5428128b386aee308242728aa908d4b2250e5b050a67d 0x2d620211ea32bbc5114a00872fac5eac176181ff3f15354f17c6035bb6ae2aa5aa14094b8949a08f4e953c56895dc0be8400949e1465814b22a82e0a3b89d465788c11d9415188247c1420a0096a896aab4eeb2c50a167b60e114200f982a05c7702fa3e111928f6f494151246100250621b5a74a7a058db6632aa60ae3aae2a 0x6152c503e6015242b0e5f1424361548573b88924c15c755c55cb500e26847845a428aa316c264faa4516e687a2741156a491509f14249cb9814e190993eab7344a6cb9b42b4527c5120e053c4ea6cfee6a8a42b289d46579716285a9145210bc5ef68ab413a95144f4b30f279a451e8469d8553b914112482290d30571d57157 0x1da9045636d424ac5564d39c5e66095c242c90dce97c4121984ef0e362004a09080e2229b34c161ad0bdb8eae2faac5c55ff5c4ff2dc2572d508f4f14823f8aff2c00aec2852a9a49d28a3c5a2490446cf8f40a1558a4d2ce8055c1c50ad71d85800bc2a28f16822227c284031cb3a88ea408408f966242f1e809d5229ae7087 0x69329862564d391c54d6e050d06320a33fc3585de1f00349d5715038d9a11e3125859854ce38bf062a56a0224a51914b374d53a025f0f4d8b04b61810f44e94922a1107e14a2c9090b0501266185518b8806c12824217538becca8846a857a94d62758a14420afbe185926b8e2ae5c1082911fe7d50ac813182a6f08497b5ad2 0x7b0173c08021b8ad5cf481a4cb272f864d39c08e4407fc2878e5848238432a66e00226645431b8e3407ec4a7d2b31a11cdb1b7049b88d794e42208e24472443243f01dfb8a0b8470e45b802e063318fb143c26093b2a5e1202654cc5101dee278880c4603ee93024dca72238131f075599cbb702e225a86a2290ae098859558e) (l 0x631e5540474ea2aa0a6df926e0400a07cab09d088483a0a15631e47527516c343779b7f840e4411a2212f8aac050a6d3aea0efee2aa811c98d43e6e0a98177e6c00c360903046a9748ba246ea356ee9e74affa86c82c4eb14291c54d4ac4185b25611cfa0913c040d464681319df36286c8a91c9580122d8912c0991c00911a7 0x4aa97ae756122f9f64916d4e28b14a211de1e89d0a84952aa4f31ac472e284585deb3aa4d03592a302671d49a416293a0f4254648ae2cf66afa453093f024f024310df142a86b8a85c1d2e7397d334d59156715905bc121c0730a99c367c7f5ab09d088483a0a15631e47527515d5536fd9a0e09c2ea811c959561f444420a15 0xb2c22ae82ca6b3206506c148161fe5353c82bba3009603564d400454b15a82cbb6022994564952950884a9c89786a716444d2c4e1800b4fd6008a972a54a7984400ff696d518b12dd92d99564d42c2e8b81818935508f50b10e5ac27dc6ca006d2c63c280a4295cac31e89d12a570509432a9e8c27d9538a7c4919c918d2c2cc 0x9046a159f53cb340a13feb81f85a6550965ad235a3d5219c422118d52cac8ab002c5abb969c2b9aab1ba0ae92bceafe2c18b1b28008b542b534cb242c44dba40429a4a4c523f4a96a906ffa9c6847b25b38b25ab2aacb285850b10f0394145278994d9f6fd612570d5838bddc5fd88a5f850f081a62a14094b8949a08f32369 0x88478ba93850037002c26bb96e92bceafe2c18b1b28443e284a4aade111864b3e2e0844a38aa77fd445fa6d4221db9700295e93857f160c58d9606594d42d6640ca0d8292015353c000a4e5ded18f21962694c719c8aa3f6c91cc09ad16ad66bbac38b0eac40a230c4aac91bc251c553bfea22fc57a28022eca8787c78165d54 0xfae07e14916049cd9f50941221108c6a9154401a5958b562e54677818be96c24871e8490604c6c0c67725162a5226a160e03215ca455073fa2ca94c97662bc8403c91fc25b91ceabcd90e5b0bb5cd23d9114a81d2f84247728ea250dac622a8a162ca02f86d98f0a35ac35a6cae6aaeea79897b60e5ac9ae3d50c1e4b15d1503 0x6213ae10c5a850b7b4411c54129c4acc923dbea2b111c8785c0d7154c9536573577c5c1a84a09ad2d6f0a82e89ac3e7938572d5e757f160c58f55a40a45dd40550b0fca96465d7520181d513080cb2e06a16493c02a218a4ec229a418d42012af0a410dcf54c162f789961352155ff50d9e150b53577a511904188cfab54668f 0xa6900cfacc3c4a8a0a13d50a5e6d1524122a9da9b7f41a26162894f094b7382b1595b82efd8ce081122310a89a84e883c4a8a0a13d536fddf4192b7aad82d873066c98f4063c04a9a4c20d1b6aa29906c8a80de25bc98acba97580cb8224e5a4dbc24933f6a972bacaf22af0a356d077701508f84d5c45c0e2f7dcca2aed2804) (l 0x95313a9e47d08cc244b63382292895b82244620a3c4c45616e3f85257382b0b7124d82eb9e4018f244adb292b724971188027004e269f13febc58c82d849f5756ac2887f42b1995382094f094b7382b0013844893790f4da2bbeab0394875d913f2ea96e094f3f2231113b25c6a189d64f666c98f4c82b7aa08a3515873048e 0x9f2a3e691da31aa01580940cf625484981cf348ed18d500ac04a2980de746ca172ab8b962f586549e4009c929c347d8c1296fa16540f0067f040894fc94949704c58b26256042f3056741f958784f542979b4549048aa76a6dfb45b7aa899188e245901c330b69f046d9406b90f421a0336928cefaac06602e31e8760957249f 0x7f26285838c0cfa0d130c540f5ce2555f1d01c84469aa345e89d5476a27204576c36bd2d528d096a68523813060264a670b32193443cc4a04478c42161a36d5453c0c06f5c574390d58312dedace2daf0a31606108f5380e03612c72ca94304de3276262827312c30faf9fa2006553d58510d255930026f12bf12bb0faecba90 0xc0989494256c4ea7f0962b0064ac20e25273925a7ccc12cb119f6a3ec461610af38d311add3a9d00443c8e9223252871b04f630cbf798c64d827308607ae712aaf8e80e4221c448d1a82a680d425a4b9bc08e0c026d4ce16629a2193447d0d4aaae8a759f9009b6a009dc6f0c2c4395293740111be5573c9e508ee2e2248a9b 0x159750b181ce4ad3033e52421dc7820410f5f350805554ccc4aaaba293db3abd7354002423acd88f1774a3125da51466255521f7163cf4656c8e08eb67425aa7901e84401cb2d5ce32c43d6c262065d1a30db496e3312aa81a95344637845c11d04cc9892cc4b3d5d641a53979c98a147924ef9a5aa9729661181c495eb79dc3 0xa161975635402a067c26b172c5ea366d12f51141c0f4aa711e2861308340e36c288a23a1e974e330a493a5aa5981c08962ce096a3ec51b2490cc2d3a9d00447483f1c31780ca5fbac598618a88629ed84c04702625aa670864d100e27ab412fdd130c543c1644c1b60ce3f2a47022125324bf152f1564a9c897a37b239c4ef66 0x9579432cb10d54027730ea0ba34806791884af9c17070cd2c9caccae0779924f69ca29ca4a31aac954340cc4aca3b08c4931c222bab10c5304ee61d41746900cf9396f02dcabd2ca0bb9212dc91d850f4cd48317bc2cb0ba910a0994d5dc508f265551a0116006b17c4140474930c8ba25a625861f5de6530c4379d20683600c 0xbf21114a04c3ed6159ed446937c5fba50a936c287d38834dc580812a8a7d02735d588629cf880cb888383201ccfe6a3126b84c443ee2c6fcb0e4faa2c0b401376a028f0812a849a64b801661b200ff0d175293acd4a933d0978b4d906915e0069e36eb8180de4acc09dc0ba148719040cf9396f02e8abd2e8722a896e3b12658) (l 0xa66964e5bc121da66cf827318621b48148bd2c3eb3ea8b02d004dda8550970f60389126c803fe8344c1c16475d5fc505d334b272b32a292f0487819b3f0229040cf95564851412c8810388e5a514a319aee019895d4105894d8763503894b02cd271870384ad87b538a9f50b443bed41982596233e575791bfafb1185b11bcb1 0xa21009fd50ae8b211c0234b5a1cd00a2c4aa044b6c65019f5c825ac10ef76246b4127b92798ca2d049de49d607fe7810eab9ae472150248c1e25aaf186412ce08887e11701906c51e544b18c0266455c6501255026e140a0989c92891c12d712cadfaf4403232a2ea7b4939cbd28b42cd275b507120d363b22c1f49d755514f 0xaa063ce3a884b066f5e225536fca30455475449f4397565052fde71500940ff939631560d430db94a411c141e2a04d047a1436b914e2e07e09b00151caaab3614e2685714261801a40f1f24f81f0e78dc8518aa8a50003605400549f61577483b62c08864e8a40193824c71f62e41e9494abfac78abf2c8cb3c39a6102e0697c 0x95f058955d1536fca3449f62dbe39ca601d740a1bb5dd1591c32d1498426b19b34a5b2ba4a2f2c40ae02dce8c06a8223709aaf84cc0a4468ca6a81592519753804cf488050d73a035e7015d74601be6a802d426b19eb090d4651be2a4159250ae4e0133e23562d7ea30cf4196871d44c5e43d5445c0ddb02f745641f80d02007 0x35211c0234b5a1cd278380ab93200963246d57cc88c009860546a51ad79384d57c6484cd33512d6a4053a158f183c0293a290230e99a8845226156528001b50a392afa981570c09718c94abb04cf130af284d7240981593a290099f731335211581514d3a808c7b50bfc72101c82c8470d227ce3f5281e5d5941563249c06f77 0xa2e6053a66a2114a1c5594a0006392afa9c358d545447c56045ba06581518c94abb04cf60944b7928182a530a6f95c055b11807dd692813dc26a39ac9093fd480f2df7451170246b910e014219620ca2e60538ac18c1f75c8b81ba26c177fda3904d55640141ab7cc26d931e503b8ea500038cd56af0b120286bbb98e02abc93 0x112df124928ba2176276944c11a89425bdc8d34a1e0ab4a1636bc5279c1206d1cbab282b8ea267aaca8505df1c840905492727962f5138b57cd2a5000301bccc5bb0802a4a6217c2e47219012346526aab21c75eebf0ca251384e2d0689874a0500a7ae64c298151e1e4654b7f4a0e1ad65a426a39a5f1920f2d0e10c029620c 0x207252cbab282b8ea850d3133dbc54d8b62d251801cd2671800a26aae4213028fc14e45bf616f72009e4850cf649225c6a20440c8251b0ac8a141914250696085a20b90104b809249b15324c0a06484d360f818946008b0bbceb49b32221c24c0a3f08625620ca2e633384590c93d42ef4d55c8426051f829cb0b009c802e404))
(n (l 0xb1640300fbad253c2813dc26a39a5f09992e7380a948d4401974a3e75168a81e1103201913e550d54250696e8410b4417202097012e73ee90c0b6953028190cc54120c081212e6329b4a4303128c01164302ef7dd2e05c85110e6ec16d355e050323f08625620ca2e633384590c93d42ef089b5e293e6741a048a742b009f9c1 0x8a4ebea70e2f558d565138d1899e2efef5858901435ddcc70155e499a908e011a5ad0e693c1c055c99004b19236abcc009899172709aaf8c9119b2c9860982a9060088973266a5104b59715238e29d0ac78c1e0149d14811874cd44229130ab2c82ad42afa9c3025c08da4a5138d3a899e1025d594162f5068493b04ae029445 0x58265421dc67475821cd4408417022002f900da1152897582553529b541e190285077b0cbe191d3550941a582158e3ec5c83d2a10ee33a3ac10e6a204212938b803c2209a0b275890283585860a49817b1cbc0a0640200964e23521009fc5c11a6d4789266b152bb58140c93a22a50793e1e30bbd0e0642acdaf04b7b91a7252 0x400f787ac323a6aa12834b742085638fb1720f4b3a510a10421dc12ef1702213c0b2758902836040c1456666167c05032188051198a6c030a093ec0c00f1f24f878c2ef64e2354cd442050533a22a50793e1e30bbd0e0ac0c845565068319b5e096293afa9c392962f558c4e34669899e9a1297843798addcc9914b45f192129 0x788423545b4d61231f1b5717a8f818946008b0bbc97b97264420021376390041033f51284b8bd44e38eb38240cf609772c66d7c94a0d04cf4d561300a1428001ad5e1602050689cf0701529f929d8c04be8979a6452d129ba1355f192133ce9442841087704bbc5c16240a0c1324a6670148cf90e11a31b5f352ccc5603c2206 0x475406204ac5272104165c01e1102114422340513ec461c12c9c46a63274d5d85311c1080120f108da1170078952c084c4bfce88a941e4f878c2ef438bea70cdafa4b0c078a04920a7426aaadaf0498e246a12a705c8470c3d24a8e2cbe4a500c4e1ec12ee58c4cf6095e15900734be084254307036d2884097b1a5ad0e68b4 0xe0725182e1fd232a61f8f772eca9bab9ca956c5164d631111e4aae1cfc939b548b59d84212a98c40140c826289c74c6b5195467521d480517953d577562054d549059034357303cd9e152d0734be324095c90b7a0a959d025448284d047540faa7615d2d605241034b3a254f3502a504a83818cc48d082597144bec0d2dab84d 0xad5d052d941442aa4c2c5c28c0ae4a87eace2c4eba1ca0a0a1cb279b7f36254c8159654da3300cd12bf19c01165f5949633561565150c36e6294472504ad00d86260e23966054ac65b9674a104c0cee1d67981b04012afa8825c88f7a4e9a89c98c1e11032119818b44eea1292ff288aee2bbcb24a8e6572d30eb19c4f13bd47) (l 0x9e1ab1347a5bf851941ad444c0d780a19c9502d07eb3aa4306d3adc9d7573a301b527842aa4c2c1322b834bca937af5844c3c86a3282ba037e041e4313aa02b60fd44bf9c955abf6a4f0158446e4a5a7262e9e84cf4d13a294158d501bd2c1c5f8803767d1817ba07e07aacb01a566eba300deaed44d0fa3740fc658176d7851 0x931b1fe9ca54ad6e0d080a860da704d2c89624b722352567770036699504286e4c4b24af98758571ec4a9196080be61ca57585a098b8989986f99514620ec4ca130644bc6c4c6783744188f3133d42d22d1bd0a0d2345c0b01bf2a185d641f81f2f74d0e51598165357354b2bd2cb4a0a2ad7e39aceca0198540b45707c00613 0x1947b505160414b8bfe446fcbba8d9772a1551a470887d46aee46ca85218288b4780ca611e157952dd49f567554951f07a2e1101cf3c82d13f2ef9c227903e0b442682391880b4d412e2d40513128f83d170880e79e41689f977ce113c81f05a213411d22168548e5295c1014daf2313504b8b50e6296a7801a468a2679461fa 0x720c0d4098fa8b4363080c6954565065ed2e256f1262e7985924efb19361d7aacce4ca0634080c3610c54c8d8252d7164c05267e5238a18493946ab57c50b152be0758362c4418ed8261cb4202c14786c124b2ea9609c2ce8447d1c4baaa60d8830e62ad5e6d7cc6046d27ac066404cf0f86994d66259555ea52cc0362154256 0x52d2ee01ebfe4264d623e6270abfaa858269fa52c2a50263d43a00bea14ea1aafa5095cd50aa1d1ca8a22d1ec3a828b144971098f4b08104a17623e6146ae62ad5e52a36bc6e4c688dda65592d7aacce4ca0e01609604262c46cc65ec0fd99451818d060052e03ee759ae20c0072263ebd1e6040fa2d3e07eb1b010b81071260 0x21cc97963652cd8854b8a228faa095055bc061b74547750c88463e1944ab204c9a5a2eeaf47aa80e49961812bda8b40a5c46ac2a6f9c11b750897d0997026a94048ff9113b245666e12884b0b3ee2addc9996ee5cc4aee0d7619f81e8991866f067d52f5fd4aad42c134fd2961528131ea1d005f50a750d57ef5b0ea018a1491 0x1320156e565133d8a5e1545c6512da229e6693a4a134f5658024993b6440eee4e5cc944296d12099a49eacb004960aa62c8960f9a38398a2a924f51283026789594cae7accab2c2ad5e6d78454256255bc0fca5988452f6a8e430dafeae92b16a3c2814a810c07aa0391e89a82baa595173855098c6994278ac0a9ca8864ea1a 0xa6a0720c1ce0f5407a3d1350bb8aea965122a2e780e150773427342ea7272dcc6509eab04a0197d4534432750532858e153288b944296d12099a5098f82c146c39825617bf988b552c1a5a5181326380bba0b07a2575072b17385408a84d94276a9eab04a4327507325f5995658500d2e28ab272924f3a12bf994464a700b040) (l 0x90f2822ab92088da7210e2882b099f21fe0a6c9c2d69234824258713299c6bca4c3d89526dc115cc3d7d2a44352fcb0b04cf90ff1336469063b788019e7d06d1d758c555207f95803d62ac2e02602ef70328020ada85c391048141c1350a46db2ea2b0af7ac88a321d557c17864fc308023b01d1f058155859cd55659094643 0xadf441110128a402b2ab112c96af9285c77008cce22d045b02fa3e05c01e1103211973d03d182a47eaa82f0e92c595f4269c5e2a9109a728cac9ab02b5020200303f9831d8261f5134606568e1fce212df40cf80414f9425020883883c60f196032a38a2b0c02d40808032b47049700a46a12b9c9e9102c2ca8c3cc0aa6289c8 0x37aae1ab70adbacaca0ba924f1da860e59a80737a262e93020edaf208d18698000519193a019ef10715a5e13ef85909959b25071c4cda6f5a5a6580a1cb27be836819a1cc8557914832ab2b93aaccca561b450699500ff000ce2160a0b15738acd8adba8fcee8d82ab8a13282eb1da97eeee2c64ae95abe41505f66439842c1 0x7ad5ed57cd61d55b02f2a953e88f8148a245a08964c4cdc0523023692c79d5f209133312fb647bc2439c4226d1758103100528210824d390265e465165ad721804186504d6955894dbf018000043baa293906556151b6295eb9123138d5783ab332af5d0cab1acfca037ad6a50017503fd0a30cb5020205611bd89de4b5c8e00 0x41bca2000433623789772c6293a90a8d68da20911a944a140f02f555d6455190f5abe6b0ea812b133f00e8f8259b54ca245a084cdcb628148c1c40f853080744da8086200a5047204cbc596b5c860106194135a5562536fc06000010556496d53f0a8db05272084cec7a3864965c1736d54160f2e84dc9575915493591c35864 0x8c03226963ad060c8936030134b504b74464aaa103c78c8601401d1f02c9cc404589af0c492d180648e6ea74012245027c9a396c5668b6a8142686b0d05de02bcc4226513562cdd4190967cd17ad3ea52e4603282e505e212a00204da0a8040135a55625018150041b7edb172045ae018910c61940800c04df848309740210e7 0x227157e942e392bc325a142a23881e190231558555d4643d6af9a8e7262bdabc4a84c6408454a9c7ad5f3587556e54b560d5e83070022c344c499a8c426bc30220851529482133b1dce1951882e6da8829b23523c1b5416212a74969c5574115005455841eca140f0c8118a52a85eb7415759154640647cd61d5219ba20280a 0xd8654885a013858560b21462128ab1f831a260bab668a450bff74034ace35532d6bc1b7e00011583079c55b756c15b4557142659d5666521563b52fdf9ad5ff65026cdb802340514a5c8d06104a205ce0504804d6250a8fbab6c48e58166d5780c8924ba47154c8d8a1f0282e04831f6287cba9f948e1c356e15b752cc9270f8) (l 0xc632041ef10084cfa09ab95232c4c09112d982db96a098a8307089a708247148994207c59a62f7a5a4b5e35bc721719624404daf52c8c56d9a01bca452b00bac5585fe5a0a30176cea8a0bba07e7740681e0ca532d55d587141755addb254696be89a79abf54911a43530ca040060040104d4c5a04cfb5f48d24352a4269e6af 0x42ac76a18382a7060930c31f060611a4b8630d3019c90900010b0c096fc8a3b0c8580b24e005bcf48995da5752225075c5ae57408a4b7652152db949553d49955495b856dd67152193a814811920a16208505d675599942ff00d3841238a44cad794987b12a4db822b8e5960484e1131323bb61bc2e1870621cc0413531e64d6 0xdae311689555996688ea08ad8b26a867b63e40282e6c91f261c8941816d538d7824c7123e2d4ac6d8c422659f156259c14a04aaa0961f0dbf78c38fa7a0105255485108a42a00489946304c8301033bbc61c7d3d008292aa42884520122656f55c356e15b7520c927c4b0000d052758e45501bca354944e2d7f1982eb3aaccca 0x30793d01199c65d59084f4290adf28b9b247c02130f0102a448b132f188b44aaa6688ea08ad8b26a8662e11283031c299247c5a9b151b6c6213e2827b636c7211800a388a4238d45c0f416c41bcb3748c1098c95e5a07808ee6c5049e35294300147c80505cd923e8a3935f290a136c74f6a9c9875b567052800961f0097cc8f 0x1216448a089c2fa71d50e07a3024b5412a72152eb92e9b8644dad8409af898706804badca24bd4821256136e18e027102090b2c389177852612e79dc25cb1367470ac2e625025c9b182e6dab6e0260d067744b656059dac5c46b42991b0a8b0a89bb14292e384ef078441b33204628640bd55757a15eb57cd61d5136e311c41e 0xf900a0b9b247d147261c5d594b55b5596538d52326e64bc674d2efbaa4897cac6d8c4226523167c504b5895b55beb6dd5f750c37392be8a5003e0cfe000b23e6b0e289eb93a319136f25db15281c38a84dd8422d6a0f09955b951a14055d5e857ad5f358756c3a0cae4020155841489892f380b482a310933092b09b7404e204 0x42522a5214e541819424629697ad2b1b63102cff23409cc4b44298667017512b19dcc8166b5f87c28cddda9eaa928089c55bc116afd2cfeb85a409510137725ca5c7a548124cd2b16a2e9c8d3a9ea11dc757c46a010891291d426fcaaae316642d13f68051b32cd0bc51738102f109bf66732f911477eb0bbd6c5ed826fc979c 0x566e06507029b591a077e3f5a294b0553236286dba8637129f01fb328a312ba054e0c12600fb9f009376dc115c0805c26f6e05063b0912ea960270c287a90b01aa7eb4258137b290a0400a3e0931b70153a57418194053beab1f905c5214a270282e04807d449797539048daaf78e1c57dd42ef7386dfcf47c12636e02a74aea) (l 0x47b683bd08a2978061619a594141320ee7cc78add290445946089544e38645c62cc85a27ed00a36659a45ce7008a592e545bc9bf923db92b1b654c50d6257f95b757e164c57f15f957dd596519132ebc723800abd991944ac029b81944f438015156166fc728b8fda19143899759014e032848e5636c5895f9505d4dbf9e8052 0x22c1e1901891dc2d88303e2ac00de3567140bd8cbe0daa1484dd466d5d4058895429525d218471146a646c50c3e13870ac8420c0822c624431885020031f844baa0150e743001a9d2ac8996285280000195428183938754e86042109c192f79de2ac04c615909cb10de8e223940c5a2770c56e82b4aacac3ea0caa149316475 0x841b00b39f246bf84583cb2195959f5a084e3d53276004ac522a094b205665a3d725211532e0109d32d09e1721e558f5508fd595145c8273cd6085da358f8b91918c86b5dce16c8e964058c841c64a0006df28a52297dc97cdba227161f00a8d522190312e0c609f0116431faeb37954838e563f51346431013880462851087c 0x9f17b3149c4e060e41c7eb22aad5e390c55c354bfe44be43528ce2ab90896824e4c85a210b60b803c7416785c8905518796948471a8b81e82d883789cf09c0c16728d6562b585c85326895615190272c877c14ab12c7aa42011fb8d40ca0615d4042e45171e975507d652d0289db12673b0aa505484ebb0af6e422bc97ecec01 0xa8048086cfc5cb17ac64a4e6c981c4e5c276cec282ea941521206247e4c0613aec2b056edb908e308af1658440a064644b4ad1a938f5047605c0a454129640accb47aeeab409c9b804420b800e9ea5423cad56b03e153918c86b5d6c16c8ee086b1f00786404331605052500038c9212a14189b3e8a6e8059ed40972cdc00008 0x419c1e190471142962558d43a5190861ad78c84101bc0974286cfadca097e956458a1414d89db3b00c90bb1912d2b46afba019014148c80f8500a6401cf6ab80d9f28891a3fb6d946a8c5460555202ce7603202a44e7cd67cb4a0aecd1ae463e38854c27d50acb882a018903c2ef68738f8c8ee416c461c641250a0958c4833d 0x4baf2b741d80509fc4225c42fcfc95d66d4fc28c886b9695a357e1723e212a04c1e135e07854ec5643027d50f8c8ee416c461c3a5190862a74310a148249208982d17ac62a89d24aef0a058657209971e97757c5148a8252c81598fcfba0ec17955d9444b815f908f0a16ac868d824e5b23b856a89cf35846b3b87c07c2a723 0x19909f804baa0558c2a83c2204ba82633ea801dac4a1d2c50a271eb520e3f5915452f00da3528d934c3e76058a0a955284ebb0ac127811b84ef9d80308363f8ba26bf8c89695a354c364c2e08d098b0f8019646831421f2a646c00d1c46cf904044f8aa199c8156aa4ec06057403a5209172874a984cf8a08d2cabb2824b51ca) (l 0xb5c004d1b72988c441ce01020862110060018c8ad2594ae13abe478c2ef808ab1a2534e2f58c56575a3546304e6d519dc12ca00009ed713138f5a9071fac8aa183808274e15916ab764201cbdae01b97e17332746a61404e204122f50150047c64685a3d0d6b83cb3a130350803e6770e82ad817d46597de7c0b82d8a1327791 0x21688051be2cd0bc5173aeea0425853891283031c14b9b12b1b6310a1d68a2d83e00f0c80847c508770e82e74210b605f471134e2e04405e44d8c5b03ad804fb2395d556235b058e8cb523cb374c561f191a168f417ce0507c55089c5a6c319ba91060f883cf8be4451e7c26273f5bc6177af0b8960b0c04bc84a256d6beec97 0x8941578e03281f1723239154b6098b4ac32f654bd184c7691539c4c8cef4aad26a6403e23caa646c50cce166278dab2e184eac8b220917a805b601429946046b274e4c6e2d526336ec840397b5c01317b723e333f2113a35308604410c4220e20a809b59d2de3078441b31f191dc82d88c3c045580122f58c551d4aaa34f18b3 0xb4ca25bc90aa1a9c0708e1725960320c4504113af028b07074b89fa0f9b5614a223833141ac5c960e1831096cd2bdab31834f9825b950b9f19c69cc584c9d27a965bd4a6d7af598621cfeb61fca809f09564155abc5d517d4532c770b2d26ac1846b29c2b6638330960f00fcee94998c4308d614516d453a4573271c86454da6 0xc5986a970960d3439c55adf69544b710c2559fd4daf6994a345d13b7265b34ca995c0e06429ce286cfa653026f264f011313b338ca4ebc1c1cf154dfa198a0d47645c5c947c3285382711e714dc0a19d283454c96131097f2647095b13a87e17db4c864c7e2e7ccc4acaf45dc1d15f9551a4713d2dd5bd4ba1ce2af6a924ecd2 0x688d788293856cc7003ac1bece8a05960c007a27764d57208915173c069cf78ac2aacb2c39330d7560143168027e1f8247f9c02d5646f55be50685fb817b1cbc2479c75331412c1896061a8255650f1e0684d3cc652ec5d7bab249d644fd225b603d6a15533383c79331882f8cc06d7265f028f31bb226e0c761cfd75731965a 0xeec9aae4112287cd826a2e5ccaeb259ebab0a3dc75a0d77363b699ec0b3c24b82cb095377001d604d267711a89df93399e4266f09571e0f38092d1ba07e774ac88d7cc63e1ad79e9402d2a8344cd6355d9391967f530c4309544b70712b21386143d5652d769c34e1f8899f2cc14d836b9e446c84ab99c1681f9dd162cc354b0 0x2ab38cb3a28269fa52c2a5143aa1d49e3b90479a95902cf13bf79c2d15911afe0d3439341821dadc9c75331412d06b2d2276e46b63f609bd9325a46639c01c80f57a28b541aae4a31a2c36ca030066f06f302cf26a84f3a915bab05bc0f5889dd0ea48a278ee41267f51827868b92ca132ea2d53c8075837d9d140b2c1800f44) (l 0x24f00284a003f94f417782971945cc0a7158e601f722504073966750c1ce64a8a17bac6b8c0044b01ca2d489c050af7ae873a28e895556bfa0d676595d49276a14cc4f52da502a3091f2f8311a925f9130b36006b4a87ef02d31a00a15a951d12aaad5e4b2dc423422a6e8d04cdaab8a6dab7ea0925018fd8a25804e2c201008 0x3b160524540e0040c184a42ab4ea30292895510af7208375b2e5eda3c113cf033f43a93230cdfce00270de633142ad0ca9a5c09a643626abab30c433cd47b186065c93498f044f3c0a5c09a1b931a9b1463436012a16671347837786e4b124d167915e6525045bc4f2c19f9806610463472abe32426625cc796cc218155052f2 0x1c950bdd34d850f1d00b4d41ab94b342852b43acf0a01580022271790cd8676122a612c08ad3a8c0a300422347d9672225554503c52f225c41088d0144fb0b27a0c85599855513efc8889ee782158140c9332b23b3abc894fb274501bc560f5e48380f925a2d0ab1a8089602d49cc1380a165451d12aaad7eaead8004b0dd6c3 0xb98033c22b1acea9a9d8c00444e0b7500bc8ad7f452cf6a1918858a9a8c4f4dc8a6b1736624529a7cc96dfb76b04f4dc8a19172011da786446205aa805b9813d6c08840230083419ac4a313441a4ffc167876186219e8a4a032190750b922a0914d2844b31ccce330a4a003f94f4057810018e7238573d4003980c1dd55010e5 0x5be40bbdca2c04d7e147d35d87400033807fbaaa7164109eb9f23e40214c282de0315639c8ed5600e8027c3e00800d6c56b54a3e452daa416cfef814348c86b549844189eb50ca177825fa56b5535b9359993df6627ad01bd0aa3a0001041851309ad5e4526af3fbe914d560091c282d33e0abd604f808009a0149c3f796af44 0xd88476a50aaeeb7d6e62940ad5a80098555259231559140e0cee213196ff543a934a0608958216095941657519164750a0692b58a8fa3400128943296658ef1c60c87569a54d9ef95013e218c89ac5138e055e380a1aeea09620100c486c053adc480b1f4cc222537caaa358aa578c014b4d96c6d26c7406e50a4d86028042bf 0xa9454b3611ec2dd59005be8880b6c50205ae4db61b769b5c072cdfabb2a86574564d57f968859b957f4d328849efbe47c44194064e2f9ab9249b4c242c9524d51af8e0056198649b5ef0ada03c608b62f81c09aff6168a2c208916a702502f80f3c7c0481df13db09ef0d4008403121b014eb71202c7d422ad5a8a5ba7d5244b 0x526164b424fb909ea17ee018e0b828b0817580aef84079ce32b5ca614dce0b770807af3430659bd916ea4202e772400a6e309ff6809a55178a115c6e6800a227ec009c763b0127b25040d84453fc76053134c401c9a029522a37a82895d57a5528902afe9a951ca6df09f702e31d8ec031a2b27d3f0a27cc8d180406ccd5695a) (l 0x55a27c61dd5a747109bde201a1caa4de66a0097f57f00d363ba9c40892a84d9ce20f237f41a0fe2e24d821780b7b249466fe953a5967b5a4561b5e087f2505301d2e141e1d704ad26b3cad32a792e1132a532999b871fc295538f2889852954ccdc38fe06974d2888a810fc0656ab7851052ad06a2a043e078d0e137793758a5 0x56d156a8103c6161040d515e0bf7ccd1051f128480b307f003f00b10cc3025fa31183c183a5165b594d40cf77960c5a5967c58b161e503fe936d1576512de9959f9523d20177896984b4b82940c8aceaaef2d30b3eacb4b05ad1aa890009425659f15dd540883f17081038da44eafe82b9414250bb3a6a0081c6d22757f415cb 0xd66254e566c4a50acd8a6aa968d0f61b6e026e2213ef6c68c358d51c64fad0221a3f5afe873ae0240d2c501852d6950290e7f40aeff2048392f905fafb9f13e00f08f752fdc301a08553141ea031ea0406e93caa183a242017c22d778f6bacd6acbe13e72b69c2f80cf2214c2c208026040fe801c3ee7c0dc141ea6df97c27ce 0x88680aa5fd0e629aa6fb1448a826f72d4b557a424493db0bf709ef0d425829acd896a186ae6a8a2b0221a3d4121c9234bd2b05e605ee2ad49d52794a839080205ee0338403f9060e21293df7c8f882e20f52a0892587103beaab05e600b40fc9fba3801580427e6060198a42ffe5855312aca46014a9c55283d28286395d754a 0xb72b06f876d6c48f602fb28c46805a1e955396d45398cc0727de5d527cbd0558b1216e816fac8165ff40b5c2dfa6ff0ae8d544fecb4a9ec05f60ea61e977e2e89007c8a71437fc4c909898f3886134b9cb4a2805ca6b47ab98a619b6e5d2e605fd57082d762d4b4df2bc71883d420060e04b88629acd88a24e6ad55986a28ac0 0x99ebd05059aa5601241bd991f2c6655af268094267a5fe056e2bd04a9c2c492ad5383a70095e406c584efa9403066ca6d04f888ad680a4e3c20528a01729a8a071b6e9c0de962997ef2dad86183814872bbde05ff43cf70fa293eb398f88a2c2ab1caebacc4bef0f67b87d16731f13fe8db589342ffc13ff1ec88a5902cad4a 0x4ddc2834734d85560d6bc3aea95ac1ea61a878b402a66ee004504c283c760173b16140f55c8a059fc30085e4aead528e4e21856a5820e6aa713270f398a0bdd981804166daa5230ee49212ae59a01738a0380bd9ad5aab5e8282cd52c3c23160b771f2c67c9a5ab10a67614e256661821442b89e58791f2d5a995d956bc9a025 0x2a66ee004504c283c760173b16140f55c8a059fc30085e4aead528e713761596d9c40fbe4fbcc26aa02f65a960839caebab9ab5574a2cb6a01729ae60731453175cba55fd57024af414166a95804906f6647cb1981284cf083c200b7babd41eb01815970b27201419f18c48a03fc76053134ce4d538b38014109b2d97547dc87))
(n (l 0x2819e13ee83596b00365c2e5113aa552999b870c0a05fe4050a5fd42c3f8022f271702eb345b98aef28baf582a803617f8ec0d31001469c55280a18556395d754ad5ff5890f646da400ffac49562085c8a27cac82dc3d8284c0bec1d4c3d2e859c42dd5b03082a8d34a2805fa58a6e62e607cd4db72d96e141a39a661a878b40 0xec271f186a7187aa044344b8b50e6528a3c253536dc9646688af526200f57f43c0c2a9e4b93138d85351c81ea5a8730586b00710a6a1a2ad4398072c36294596d5df535d075842e505d43a9b6f0f2b060eef300f094d44cf7317105fd3f01e0d48c2a9e4a7306229be10b07a8079c0bad0f2b069c7d2cb3e2c18a0165fb886ef 0x4581d0a0d868f2e9418381818429cac780ba52ad68351515df10ea6a07f248b16222b5899e3e2dfd300b62443ece8065aac0efa9d5a0d4f0174a55ad06a2a2bbe21d4f92099e9c9c2c28b16222b5a09e500c0bfc08bcd169c7d28b4b2cf8b062805c3ca2997ee7305307a8b08f9378149a921a7ee856ffd00a154272335014d4 0xe44eab9cb899e0459930ba50606a487807629461552b527c6aad0f4a1a2d60868db10085b72a9a80ec7f57f00d379302249cfc9b3d56b1072aaac4d4139d997dff08709cdc1124e661e943454876072c7ea085f824b6aefa94171fc283c03f179b98b5da7162ca6a267b98b9821e13ea3e2dfd6c48e805bb0cd38b41aa72f668 0xc06fea2e14373981500a6f0283d55a6701d0e2400a10221f74f2da080553a3866f2817f40f8b1216e8f640b7c45043b84fd9754763b004beffa142e0e80bec2f016f50104bb5b95816a51e94e23b68686c49466fe9538b16535a715e15301dce54585d29d008a7437240e8762f14526c4a9a220a1b114142e283e0e8a02229da 0x14a6a847c081cc6050800bdc0025b50c1dce575d5e05731412d1288ca514caca0fc154704e9ea3d40cf1116280e4e96cd055a8e5914309111ad556b4050a655aa1895a088b00c010f5060578140cf8b15d759d9658518c003caabfa96d538f03fcac57715df577960c500bb4cbf713e66012346abbf5030b1d0a7169d58a907a 0xd5aaba515cc575d45e2958a62eb986803304a6b16282508f2098413fe4eb6284627935abf7230ab81799813ab84df5a947ff84ff7356a21faa7650800bdc9d4c00294573154ac5375d430773965b57814a0f06061cfea408a880201361552b583d5eb4081ed44bb830f2a49d96615aab2891ec548081e94f6a54ddeb4618f044 0x7aa7733da93b78e646c24ed65a116e93b383afd01340a0eec189a50324a9d8d3b2cc2aed293c8c21fa87118bdd964b2ffa05ae16fc9d53bd1ec7ad62cec14a2b98a12f93ab890b740b7d640b2ffa05aea51629f99d39aa7b33d40e2f4e05557ff7e0205d10c641e4827fc9d7dbf1ad5570508c4f2fa9510fd4613552d4a081c) (l 0x4b8e72941f1103a03071848b1425701360e21e54dbc02e6282ef0657052819259d943a03070383090f2c58a847c4405fe56b68b045ea39538f4c0a5629850b07a808d607ea1600e3b385a94901c27776b03f50b0071c7843caf02b98a507ca6a1eae550086496765421c2f50102c1ea02eb271e21b06067d44fb930aac1aa56b 0x9ce3000a8b1576508e032e1453423c3402c8597c062901956ac510c49e0c0e295065576c8167dc3252888c4583151af018bb2cecaad2683c8af2a8e60201217bbbeb3e281ff511b54c2aa56b11050d88a0a17141f074501277f35c89e4253caa0a0d868fe089dec7f0d6401fb382e9418185e03894d61e58b16945781442eb05 0x88b8e641e058fc0bdea3261e9c83dab074cacfeb4bac14af12d6448b65d677acf94e282403ba01a0468157855527721a84b1427729c0940be03cf1f1331103a03071848b15df5095c04d8388795b45284e5d953c38021a1300085d963e53b28b077d41c75a11cca936816b45700626940001da006765228d6a86930007957ae4 0xa507816a335b99f2b8422cd396aa92905267d3cd912f74556e141e289c344c9e5c267c0eb31aa793278f278b0f8430036cb728cd333b1f1f114464d08600ad93c1fc809f55920626799bb6090faaa988c66360a1cb27a22f23050fbc4550af61d865871c08450f5014466a0e53e5762dbe040009042c0eb31ab908aa43eabcea 0x5839462b578e48277a05c62eb54f3e6e8ac94f28342fdde85a8d6885845492e198544c1549e757b55b2b413d593d3977585d27a351ca5cabf0b42b14cd6c120700512d02208ca20b0b7c4bd9765b6d44b384e240982bd2024d7aa1828565b911a93f432a6b95e25a616a0558a79f3ecbaaa83963141acc0a308459a72d4f63a2 0x63daaa9132102701aaa4c4c3796828c4c1912f144e699612133c8458494833cc9ff818daa05a194626d7f35abfe3e2135b926cf594684f0294d85a05158d542617a0a2f404b836d153f4446d86fb05515d4ca79746ad6487c1a8b09a6c4f5e9bd7a0f28c1a062eb05124936168145635530de9e04c4e0a08130af4a899f9e084 0x51b818b818f06464d00c7d40a84d46f4f02ba260e65899081380d5526261be0834c7a5463362899e5a33c27bb2a9f352fac806d86c593db82edb72b0aa8285e8b7202517a10b68bc1a3fd142f0a3311a93f4d8219502de9ecdf823b0baac2aa536c142dc5e90128bd368a9fa2236cded86f36521cbce54ca2d746ac8c4ca1c8f 0x40130166a2974dd891af4b4306a04402154adf55e9494409fc5f022194386c0aa480989403f7bd6915080093762329642a08025448aa5430be0d44f962513fc93e391c41cb48aad5e267805ee51cc34034033ca361144e50281a47fa02aef594684f029a994f2e8d5ac9515a7c327bf14330f83b027dd7c1835e835347604fb8) (l 0xf99cd9675c13c098107d935a09f5c9f4c995a003cc50dc107c059a8a2aac18bd2ce8447cd318de95175d64544bd62644c128a085848555832b8130a9568e20e55abe6854f283456011899e28ec398866962439a026f60a1f1a8a5d320246bd2804080a825900113e7b2023883956afa185520f3e2591f0bf51e2f67342e06962 0x246b06030b5704aba8d238839423a9956af7ad6a7598e8d56c95a01938a239835e8281501a2886489242aac4c22ad0da2fa22bf40a064e28866c8da2b4308818b8f2d23d894f3a018fb334292cbd2af8ae0a9448f11675c0202e8b1652105238a1f9b45f46dd44d49f6d0412255624853089b44068f2eb40a433642876705451 0xff51303320656289697d43c3ed113b4fce2454088374112c0abb68b30a882efd23ed43c615368a260529ab8382b16bef5a7e37bc5792f4b9039a1f68c2dbf4a1e30a9b455e8293ca01ff5107f12d3ef84ff48d0a53030b5707054d45a9962d79a96475447e4a534c23a7945d7f58bd164368a293cda28980e7e6b7d3f5022b09 0x44cf2ebcf9ba3ba564a814bf7af141309abd4b52ad44b4429060d0b3452bc53f599250804374a4492147b236d566b42db45f414ae80d6a6818f8a2f8a2d9b2060acd1457094f7d052d8fc4af2447f830dd2348111228a298975a137412f4abe2b82a510a278b3ae0101b424287fd92255a0db4d9342db45147e14ae0dd1669e1 0x3f219610561900db5abd0e5e70b8401085055f173ef6ad50b47ac20af3290cb0968613fb80752e527f327ef14670ae99dda49be5d23bba706b2e516a6297c2ba32102396525a510a9029da05406f9688415e652b8432c2585690c288e1132c28c6359408f317a2861859b4f3900cf28c674260c897c67250f0526a3f20c47992 0x27053181a427ec055c7614078b45f09b15755231405b838bd1d0919aca3a04d39fe9403924df2e8d6433a00fe1753b0a00c51ac9ffd230e872e89e18d6433a00fd644ddaaeea0a2b3851418da054e239b69d050120937c1a3fd142f0a3311a93f4d8219502de9fae0c4bf8517819797547410c23e93fdb9740b2c6b26490ce80 0x5447e925e4c99a9934afca84156af88ea05133c23be10a6750e8a39be62bc97d55f15aa7bb8299d51a471082ad5f4339325908398547a946f0d81610e140981999681ca82b4a2168028f0987043f7b0d652e92c01499235f167450c103d4464c7f902933f291c420ab57be00eb133c3408606782c7306a64242cae76195bc166 0xf001ff343ed185b7e930aa1e043b14a6061605bca3bab45542b55e740a3da9253caee0a67546817f7e523884156af7b56a95a3d540bab05e7a1966ad5058a8c0c6af8033b560a1c56ab9940cdd460b957e2595a9de896952439029807ec99728e540cdc0ccd0e2fc2d0051e130e087e02ff3359523451dd5a2960be2ce84ce93) (l 0xcd90305668a2b84a7504e1476bb9c1cf589e75f00656289697d074878b22831489d94532823122aaa58111c586e8a3f865f05bce85f0e6534ea8c137b067647d23e819b8199a1c2e3f7e2f852ca132e503ea7952400fefa0a5b1f8940d8a39be62bc97d52e5e6c5447d7c55f95c3528851ec9aa3a0279c8fa39503370333438b 0x590c3a64946442cab4fc269b0103d2a4cac0eba82b696a6f4cb0143964f8108a27202e3155808710067ee78b2135a8d56af3bd2058ac0ff178520c27fa4bb0176ea29e79f37477479d5eb57b9418da8b506871b4ea85a355ef508c2530388670f6ad4eb462bdcb017c94060e745a9ec921559a489368be901a0e80c7c517c516 0x26f1406dc9895832c463c003e8a183935b0a5f4262ba26ae4d0ba23d84cba2608047d94279425a06f508e5086710523d8423d8033966941f9864e2141d863daa4deb267dd75506e075fc430ea484a0ccb27bb0b021143d4a8e7210eb1563f1000240cf2d05190e85159eb537a541282f07e7148b1487248870df6494193a019e 0xdc529211ac9144e421d443033d9c285726007002152053b40a9c40b001bcb414709a805e95067e4690a6f0a6b1d8228de28204391ec7c941a1887463206466d0266ccf6d4299a64922286689576428ce941b98c7b5498b37ac99f61900db6586aa7a5419f91a429bc29ac7608a378a872931378aa939a5d9316133ec3201b7cd 0x82ca605be91829f4046054662b40c8087c141a51eb4fabe2a9128c022162d44e0250319228deaa468554118007d5422676c4ffae0043c8e2145a395ef57c15131114de3b0525c6103a029b5e28539802f50c64691840e8762f1429adc526afd42f86b58a4991a48fa0536e2972e8d6433a3f801fb0c806dac5dea852f91a4a16 0x6b80041a18ee162a8c23049461163544e01fe197cd46241831b245f257c56ac5a4568f5949146fd52342aa609408b84ff14eec594f4788ddacd29b45f46fd4fc4a1ada02267d8259e82aa50ce2cfdbf5ec9cd20d02238007dd5f15aad69057c94a3048a58c5138ac0230084513218190b0a526c8da49b60901639c1614882328 0x3fab4368be87e26d0529d21a9e863206866d0080a518874922ec82564c3a87b4a0dced350ab014c344788525943b8b3111ca4f9835ae0e716849cb8312360d4020015828730a61a030714f6909031358aac22ad0da2fa1f89b414a7486a7a18c81a19b4020294621d248bb2095930ea1bd28142ac0530d1462c788447293e60d 0x30008a833dc60806092528b4114fe0ba60e0552727908e5d8d93f4d7ae1750e852bc0e0c218fb143cced89fe91a7e5010f23895d2488c269c919094709ff5aae65058a8c22de1d0c214af24681c306a270c287811709fea9fa6014c230d011a29569e8c1aa3805267c0530580758860202f76294c83782ce42429ed62ab0894) (l 0x84019b551499704934a60c3ab9aac52b8aa2ebb3ca157c5cfb8aedf1f95ac56975add4963e4b692966068e038e2811b09406248881e7ec04d7d5c200ad94680f061059a3ab101e83d528536b61d78a92bd486959835522c20005435fe928877e451065b95e2700965b961b73356ca545e2556540c5942483174aa86692852a19 0xfa4ca684b23e37c4515a157d56a659ed56a7297e508e6256a23c65a85eefeabf8a34ec91fadd69c5ac949c14703af1ea434bc85ab03f75a086876afd03e229760f767d60a3ec39cafd2d64b4c2d5caf9ad70a892cf2b715e8e2ac0490758396de14b77e419548854990b10a8bae840f22f451167155075d510729a7ef2d055a9 0xe7640a3f888294c7007e060bc554e97531dca61a6f50c1e2a51cc9389becab57cfcb5a2d34a752a23f0fafe82616ba53b902842070aa9cbf83f74193b7cd48d1a8c0b16abe6cf08b484006186a36496390863432008843d370dc403f581472f4ad0cb614390e767f23e007e0609218ee101f5529869bd4a0f8a96b45a6949288 0xa9c88a078019e391e85268d9a4d081e41f5355b0862d7f3f38c1b3876a01861691778d08cc09539ab562e8543a73b9900b50a8e4111c43e9abfe102701b6e29d50841c3719d9403f0d6e1dee4b15a155254a5981a38a04a0312444d809afab8ae94680f061059a5126101e48b67f6f4a8e4d851ac268490203eab24a941fb0a0 0x9cd35ea96530245e28c5c92b37aa5046fcdb7ae946820051d2e891a06522de95359d30224a4ad401c8a535c0182f1553a5d64959bd4c77ae941434c3c8e92e14c20ead5756f8e2bfe03b914cf4e4ae958c21005070a88514434033f5413471069b16a49be6d1abeab16a85235bcfc832adf0c18ccaa59cb0843979c299663059 0x655be1835d2954b39610872f38532cc60b35391140f0033e9951c8f42eb86cc8c3bd5274ea420791d20fa9aad84316a343f3f38c1b3876a0186169177d74a04a9cd5ab1742a1c7d29cee6402d42a390447abd086675e9abfe31cdea9405d70c9ec48b5146513e849472405c3c51366115eaeb8030266c920c4033a287512e7e 0x81e4748091f5355b08b4052ec534c7d7f622431aa0d2c4d138fab51d7bc3d086674aef8edf04496574b1f1c34515a157d55495a99545584df9ed57aca6798c4e4451f80ee4d32ba5050840f23a4679682ad4c200cdaaea21577c721344e3d453a1c762d677568d5f555257d374933a3bd1ec1c82d18b5d704d138f0a46b79f9 0x9503133c4c3049b24c2aa6840f202db0a8b5a08685f2ec6bcd59e1b04e42ceaa2636043425d525919c107a8260d667c9032b8267abfe100503a02536df5421070dc676500fc3079f146cda25f0125e908a8ef3650945798430cbce00dbda81faa8f5e5349c90d078019ee7adbc296efc832a910c132d6245175c14372a77aa4d) (l 0x7670a6baf830683ff4d0d9d46c6272228033c925bf103ae977c26c0bd63510aa1036b7832afc8c1ae96d05350ca2034e631391144102a9503133d3c650175fc36119e0e26b86ca45b26155305c62eba4e9d4840221e474939232d62454a0e2f844f215c26168058b54d442a840dade0cabf230633350ca2034e631391144102a 0x4926cd29574168c62b45859b6b82689c793c0f9400aa2ec7e781c70a8f018b6001c31ac1093eb2287a80678559a66c2b1916ead8650e6d3859ac069e3cbe6d34c516e8211201a59734077e94aba0b468bd709c79ac3f93d41180678c62eba065705ad28099e896eca36dd8c032300bb7a05d52ae98c3d880d580ef5166d6b0f7 0x8874ea9382cd9ea01f794c002a33ca32c3e22615a15a015360a93448169e6acb0d826836e428a434485cd0bae0d2dae18c53e90fa984355b83fce205b694e8ac06d8046812cae96a158015463877194618bae241b0945f8f3dec0b38502152ee6d018a6a1ac1526068e890c1a1526891ad6b9a021c1a5bd0034f144773680e72 0x84085c5960a34a9c681ed544a342a650ddd04f9f944a729ce2fd4ae6c0899536be1003534546e528893d14e339594db440a9535e124ea88df85fb2881682d6c62b5e92a28d33c8872133f25ad602a6caa2bb537d0d0c41af1caca6f8d614db254248a9d30a63bfa652fd38281d30a1f3faa23f59ad0895ff9f15fd5ae17126db 0xf4448b198216910114f2bfeb09c8a64f00429083a03c8dca93d03533908964203c154c524df3ad569b5449d3d4feac5cafb29ae83ae735c4b8ae68ab48ad12a94a7814426605410a1c84cad0c92d25470d26841d01e4030a35c43fcc174336ae6316baed512c2042e2cb051a54e340f6aa251a153286ee0d6b47cc62d75daa25 0xc72ea6d164d072dc29a9151c3133c305853f80278da4537c175daf1474342bd529de005ea707f054db0d4aa2a00ec51be51b61536c352a837d0f00f5019fac04cf358a509a12454e9a53394c77c4fd39c94a7580e9850fa05511f57fe7e5ad56d157fd4126db846275add69d512dc9c400b5d2d3ea69cc8a9f02c1506608f5a 0x70bc0d1e0032e152e06aea7d458e0f7e4617a9de89697f039001faa888fcc0a6066caa0df46b03d4f500cf40c69d923e26794e7182a5736044da9b5f3fa85c70b40856586394920b8aa00409541d014fe72b0c16369444aa38c013daf21e1c28920067450e6b2e04b7e45c28b1fc0a799b54637807e191a15ead48a44cdca2fe 0xd4e067401f970b7c57aaa93c15b2a7053ddca219d39e944042f58147431205410a58bc4cc2390a75a815447c9a3c4c2d532eba4e9d4841d01e47480614778551a240b46c128eb28e70e1f79c08557eb960197982da1d8cde2e2069e3a1bf22e1458fe001fb1ea3ea610d56e0fd3e816da8ac3210255034112e025af56a4505de) (l 0x640cfaf559e4543c944cfb45511fe90daaa80e9ab20a8b0db59014037197759a825f8530d06ab16e2b9a6ad32b48aa628fcf011bb7832afc8a3dc286d672f807414e649f7602832f48c5d51d0350329c53ed5b2a7033a00fe02554d48a780d45988a7dab654e0674a20a31821758b88ef4798cf11a0e2136b233594742b64a3c 0x48aa62a40b3aa9b7efcad08afeada700a946b04e359c78d29172913049bb78a43df906540b7931b290b48c3a15b2520ea7033a00fdd258b54b85e701457aaa98151e008553a9083a03c8e91d35e0d0e433c9e9c26d44253cca40c40251fe5dd61872e1085b54a3edfc29c1daa147af5b1cb197cca38b54962d5e79ba6bc1a1c8 0x5aa5e7a8cfd90e9734166dad6002507643e903885a31cb67222114739410408a7b31742a1c6c29f49ce5e690008194920b463975c061e41a9341c8223a23e59a3d80e27b15ea14ff019e2a7c0b0541982744528490662640405ef33a31bdd948022331a81ff1f2ce6a04ec27fd6aae2bcfca2f272c039977546fec950d6e6c53 0xef002f538524e2eb6a48c7f00cd95474ca800e05e38852b76b7b15f454a870a2486103a59c523e168c72809ba80916d51b6a9801c0b463942fd92a0e429c67102c006f31bc54b8a05ad7110d756400e3b60291b44ab9b48aec0e727f63587b174423ec08009f2816c0068e2036075c781ec2cd186223a45b45b7b149a0049222 0x5840a962e2451c8c9a5448b18222e06460176afd4874f5a54107e7148b2dabd925062c0f768880cfc451fb573941030c90e4036e0453d83909a223e209cfda8204d0d9d462efadaaa4dca4cc141c40823148f408b1228e464d11f525e6308a27214ff1344c819e77a88a92b01fe2f125d80bb290613ff5d549a10740e900c14 0xd1273ae047e985d0d4259e1bd84f07dd9cd44b23c3202417b39d44f06a39885ff837f410012fe50cd667640250ca9941229473a68900a8c11304268f73925f14a1a2b5c10e02a9c02ddb92f9de08b5b15e8a4fca02185bd84b2641a56481065a10f76888525c6118641d127d8a73293b14f756c8a4986754e0fe007e112a800e 0x709a49c8050461a19955b95ee383e491f264100101805ee88f91686a12c01bd3357acf5013b09ffe99c8aa980f93a954c7736bc1a78be116bbc7a6a988c9c8f8531d66003f30f6100503a105845401407fd12b052d80a6db866f32d8ab552d84a41896f542b04a3f17556980e54a5b93f7935ac6756aa84b1d0d1fa1a3565850 0xc0d6c402938c0a989035b10082b4541ca222a20884006780c7332a0d4ca56dd21b9401f987b9257d384b2486d78b066963e4540c040c6faa542cedc5141295729535a0a61121d65529e1990a472079f2765753d724e4028230d026182e23462cd6baa2d811f689642820337682983aca41b25633c1957a812999512be6b7f53d) (l 0xa01fc20a00a82940ff3c17ee4069d298ef25ad1ca2821466b414c03f184f9aee335dfa85c5456742c95abd417797043ebd932b35133cb942aad712cf1016082dcaa52d652cebd04028b1d21b9549003f60540283450ca3156442820237682980a136b2aaf4ccaf38aeb52c60c8e10868a92d6a57c81801b2e523e8557a6242aa 0xf508a899e9916f6dcfa9733acb04142099f4c04c296f0405307620d11e00719cd4a60aa417bbacb4c083ef3ae0461a032101f3e4d9a58cd6e5abd75327034064203e6cd288409559ad5ea115a2944cf8b9c5bda22e45a1a84b006f96555df8ed51272f90ba25133c18acc279177899b148e593b287ea8988f8552cc508bb1c76 0x276225105fe09d682e23c602a6a29c8af3a8a08fb5682983aca41e4e6c58ceae50d56133ec74347ea4a8589e75c93900a3b10461a0232cab73e1019e32708aa23e06224083233d4e4579d5327da2590a080cdda0a60eb2907ae4028230d0494100102f7081c9b32b19adcb57aea64e06824a0800817b84066544204aacd6a 0x5ca006ef253c8105999596b2a1eab9400d97291f531215568bbc1ad88051624e3028345240bfd9391929770e5fd21b95b1c76a040c540cf3a8b08f9414a01fb4cacda809b1bea950b377950642e00203027e61a87ea9b8a4d6998f0480aa46a299ea7829c8ad32d0aae620491e005b9cd4a61662a0832ff22a9373f4314c3e61 0x813b09fe3a7cd0a906ae3d12b552c16a6dbc18a0d7d4c2ee335dfa8e8592b060509a986b299aca858e8592a4f09e458b26099eccab2688fdfa93540d7c742c95a611505bdabbe046ebad704cea830a221015173fc99e45894442052f60ad13c018e8bbe6240d6c4020ad1513332b160a839fe4a222a42006a6577d044b5950f5 0x47c4a143281ff062d84a06003f283da4512dda853cc0e024c2d1b1d60d5ab1400508ce18155052e525ecc850041d1f96655820662f1a6568d672cf05b517ee362b634ad68058ed4c2074eb8191c11966399140d26765603eb829c9c3914230d0c52681242cbc40405ef9ea001082c22a00af4c0ff0702c29247c8b3b4807f24a 0xa3782650cc612881b010b89c9fe4267be00eb0bdda355316180546c456e5423eab05156651010ec300a8d88adca82e5093e0d9ca61c09a8415828c685599440c0f0d0a584834a453060ad093f90a033c94640b18406fa97f0e80113945a93e00eb6cdc6f391490622c5c465997c85d1289a352f80d8c0a21d0e51cc1b071bc4c 0x7ade5c81b58a8f816f3ed46758289a94c7b724a23d473a02fc340041b186a12c01be0343a3183945a939884d5c6f081092c18a183d84ad2ad88b552df069d0ab70e3b8b1cca68f7a71b94656f1a340d9d096a9e558adf0156eac1458ad57328cade34127612d5e4d4e5a4272133c230d00d9df30a8ba8612c84158ad0c161060))
(n (l 0x8f129975e626781a9704d1a808b128c60e37bc68260c00d0513d1d21ce0c503007fc465983ef2f4130ec28ccaae43ea0656f7860ef504f1aa1540d502288d43740b7c6758a8a4762ca42143f061b4dc231a162616845ba0ec65081304c1ceb730402074cc4e55aa818251178133c230d01914c842f768d57a29933b0a300a918 0x25a8319304cf68d60c503011ad5e21a4492146da3d94a89a4dd66852da6e1184d8549c2aecabba344891b69215a17370b74a69ca68d2a27c1372bb0a1ba8110baf45765ad62afba15762a4e611299f0317247b1586b38535d7c1835e81360abf299b0abb095e4924f1042ca4b42489242aac4c22ad13708c2afee7a40c4e5342 0x6ea7ac55f94e394e18347b416f807406568b97505b1a0354088375c1a9bf032f29bb2d0aae57c07d41f8c0d7c1d2ee29b7566902e6e11855fd534d0039dd75d9aa4e6c50fa2b129da06d8d384c384c1817c2ae5ef2d007478d47680d40d7d772cf50336a6cdd814d7bfae05f3a107ad94b65ad62b5825356ad579e8d0de34680 0xfe29dc54ad34a2311cae690e5ae6a3284c14ee2a569a53641cb53b6695d4f4451e23b6a73aec102f97814c230d150ac06f2002135bcc30768d60c583956afb4c1699f3250a75ca74c9aa539e180548c3d6f2e40dac547c0b7c068e8594b65a89a808d89b30ab32c88746300112c0728b524852448f647325396063d7053703a0 0x7db01d0c24768ced89fea7ac24ece27a48a4652825410681c6d86e94474782e9c113c03f39d76053ce2cc23b8c0be980535390468266342956c6129e30b07c00203ac34086067dbcaa725194cfd8e773e09b9ad6c229b91cac59764c0804790e853d89871cb2315a23940c4d2801bf14da004c0d0a77d1e28e90e6e721885981 0x2b41503e8a978035d2bdeaf1a802a1d03258045803d82cd9281801d23b51d28e140be61143508e82c1c0089150b0467603f928c8163080df22819fcedaa86a299288f51ce80bf08c3414c4bd602022f217b80084d4307084618f6e32b74a3a3180089ca146922941a7044fad548cb1a340db0132464d01245281a069c113c98 0xd140655110520c00aa240b80ac7056848153754c96809d32d1e090fc516d3581f109bf02a66978f929a75ea808a0ddc5f19248601444004af220122add1058fea117c54035048a7bd050025048e9acf146a8373036f7a48fdb48401018407f19005100ff354185d55a8010faa6e290779c7ca2a247532b259c6a135dd88e0d7a 0xd1543012e64205e6009002e492dc170240d650f76030cb5e80567804f5ab8fd46a1929104e27f0400d7a06e08384803f835003f22b7c1135fc82a7e06de159632b8e02a1af41bdc01654ec92a4ed5e44197d42ab271c2b52b22ad38b202c78a21447cb2c46540b712819e17bd62ab5781fe01860ef42904a29d0ebf5b396c157) (l 0x37136f09042827012148b3c1c4b0164354cda7be55e8200617b822f81c240007e3509afe417e80c1837bbe27c00cd8371d4838c821a4955cf1e361406120a0a0290ad33e784aadc1705078b8184e159e013d8e4030120e48aa3866f53e6197eb380102f372485c0903211aca69804060280c240120a0a2b4c3927154ca555a52 0x24a2938d426be790d44300ddc554c5d02a4bc39e44936bc02612a9b1194d32ac884d0477e168a8244946e8950b7e70409eec0571d437f2e505a8121104308601448c3900a20553d9d0be13587008a40a3e48036001fa146a95ab553f65980afcdbf954b452a2a0125a6a195e10508057097ad683581586431a9a53ee23dc1815 0x5d09255b352e8b8012fc2b0d4ff8aad8a20a2334ca555ce17ae048cba024d35a5174e7d2e02abee7921816d0043f9612a2ebda6be52d05067cba2e0a8df84401a5d955b14414466994aab9c2f5c09197478909176ec590d32bf05712a4e1997951d448b175c05d0aa98ba054b9e4873af000984a8baf69af94b41454033e6d7d 0xd2d525086d78c7602da0a1bfc1c8ab19a656c9831643d4b61215b6f589b05dfc18d32ac884d047b05354bc62d8276a219d28515c501bd8a40ad77461a26455a52b0429a9a67252b66b5d2f40b2034cab22134d8011854103c25bc8602a420bf3cb494f0a2585fa8f1cc2d4eba52abe25c68a556947f2c255f8712a13978ac088 0x17c1a84d6c98440a989af38a408aa4803600d2a253fd403fb416c0571d4b2c4606fe1a2e25deb04bac54a38ed5ae5138067be6abd1de59e97e621ec347971156730ab9f4ef2af49e92808a5441f7795854bd0527940452a20f896f1440a94e8ab47aa627bd6eb5daa5a838783c1bd3b4aae50adb56c6d17d3d301a13522ae863 0xf37073dec28562ad632102c26b7d8442b7441616fb109507950598e3ec2e9a10b1f64914a81332f0828440f5524ce8a51511f64c0a9af62a071701215980b3f94ba6ec008353824d22c88b61269c181a60d2a255f57262ebd62831d87012f6add3745b8d22d36a5f013f827dda55019a45175cb940902d59e08802888006eb 0xaf8468ae13c495c4d32bc02ade2d55758ac7024cf0b8a16d03487c42612a05062f5c82c481102e12f178231f51ab88ab99a653f558e2464965d0b1f31934ca0d0dbb0571ad353f94481002e03d22a7e12ce9d14a2a23ec981530902e055bde2150baa32e8033824d22c88ab7313269d137752a1357086642b7cf004859a88817 0xf870f2e870feb9495a7d94dab68be8ac312e664072e38543ee282b5d322fa02d50ae7745c6860d4145a54a6e229105603d2821a9c88ad9aa67d0210c2f704b28e3b56b944e06feae2008ba1c3fbd863a2af62aee97d3a0886d83cd8979a6452d09647c2fd478e6134db27f6377d74aa86c0d204909e780ad2687d82b9de80567) (l 0xcdcf53544e05bc2b5712dc894ee8c3ec380f9aa53bb8951818d020328815de4710949435abcba0052343051168f118018aeb0b0b693a0c8157f019f682d36a5826ad437f6a95bc5c8b7811e51b1774992565f30402233212228d498c9ad339295b359356895ae947354469697d1d058e01bdaba557174290c02888025a846400 0x6783210043f91a631d82a230031a9602d26a03a84df2a3b34cad930615832c805167a945178d94f172e22ace61573e816f6152a372a332d1e2b0d7dab5941bf8e82a2f14449d568afc1c800ff0634cab2213411df353801624780dec2bcc0d9d08043033d53add413dd76a8606350615158a224eab457e0e4007ef9a9c00b123 0x4a870255c88a887d88a233930c1d6afb51437f033ea6500c2f77c56b552196a358f9743b0d6d25b1540a5719c32fc292462510bb0d9aca4a57210016a301598acb46a2ba489a0481c0c04200d42fc81f441642a85bf4ca900a214fa9b0b3055009503fc1bb8be3248095067df7564100090470021522598011c0ac42a8c09178 0xc9524f1f35b28e629ceb155982e0c079eb7f00905e1ddb3dfc16f3f9da557b82e10a4cd69cba4580c0080c063175f13a2d454134ea32a6622cf1a554c93c000e154e0176b33a017af177b95873b7c110022bbd03a6d104d804fda24be070310552cc0a800fea30392b2b5cb272807b218c18af76f5825ad3e3509ad04450ce52 0x6e3e0a0245c52a098259e03476996605016091714552c062548e718cd681a80056f72965707c3df08cd689032074d020f7a670a21156e3746954ab4422adc6e881b28cf1465281c8ac565b8438c02b707d036519e34aaa32adc22b0977712b258bc28fe197c16f7cd5901b6a482f673a9521951f9660b8301c900d9f087b12 0x22cf1a5572b0e7699278001c2a9c02ed667402f5e2ef038f826b5512c9900bd0d80aa5981f661502b3e98f31119001286d78c45e1678e0f841588ab5262abfee16572bd0d8080598a8c0ff60b10364824956cd4ac3a1a7399653514bc50d97c0e01d6ed2807e51b20800482ba195d509104e3a9206413020ad40595437085c54 0x18f00dac402a4b3e4ac82000a1f1208e05620881c15460499e15cf23365e06421676010fe469b062bdd35a175d904002415d0cacab4422adc6e89a1660b8bd821ecc809020c903deb38be6b6535a562ac9981ed2abdc17085266b4e5d22c0203018c5d7038d6ae26c1934f518a4ee5a965be0a8057a1b0100a8c9afb30a32a66 0xa3716a9e004a82138f31000709242a3c56281d2bfe563dc1c140493d68d21a51991909e00a7b648c1202668b560a2f036bc4001c048c12e0cac5262abfe0c0fe4698bae34224124aa228ac3a1a794d7d0794be028dc5aa78012a084e3cc4001c2492d58a8f158a074aff958f158b0d0813c1c140493d68d1ba434a9a06843327) (l 0x2d2994458bc2a8331a522f0549e350213ce17bd4802030a81409f6b952c4071f800469954c2f07b8e623136a9dd815de110623a60586a2515a890470279401d34562d302a5952a71690e4120a869954c304016e07d05befc0a99848b81845024de5e5468203390df25a815f55715c52706ee1a827bc037b96a59601f41e52f80 0x53f14f3cab42b4255b25949695504b4ab0406c682bec2ba8240d3d4455854ae7d16a80c0c68297b92521a817d610962e2314318855fc24fa0810866f92b8af502894af066cb690aa15be1009628b556957630d57e1c4a9787caa229b45939415f9b7f6dd653554a67d14e648c092e522e5cbc4d8fc1f4546038294882056f840 0x2594d6be55dd0af3036742010cb7f008198c05fc9b1f4518198ad950a5ea0a52157b1a85e001134328aa32c5db36b96d74070023f069942078abb94c2f4b4c1cd419be4afaab8af1f0b2c466a7cc24156a4a3c12cb654579a103c8806f9b251e535e80ff04f75f2a06ca3d4ad3aa8ca456a96c3979a62e05401c017e0080c0e8 0x55aa4a1063b1145d7009487b55f35307627d55a6526819860f062437c94514e2bfe699da8b042b601bfa7ea74a6c94f054780dedd18ad70689a14bc2d2aec7a02d57458ae7306a34087cb272160a4a6200621780395d0ab4a97c37ec1c1a24560a34117b7180d5c56293165a570b57ffa05c1926f24ac10d4d336cd5b4539965 0x2ba860f3d27b55a65a60a609a3359d883390df251453eaae2baa75dad7eaa99c303194456e541c87d16a823c8575932002a0dfc1e0c2329b8602157e9b95cab2925a8015063ec6449b9a80055aa4a10daf18c465d0a9b84603299347ac7e02ef806c4529007fc287860e2bab66d72b402f0073a45504c91215318ac99ba7ac00 0xc46153f953d9e2c531a52419ec1b5b9f40b7df681bf8e82a770c0c65115b95072003f7d16a823c85759322f49e93c4aa9cc213d29222e606d6e7d02defa2ecaa785119742a6e1180ca64d1eb1f80bbe21a94878d060e07fc287b66d72b402f00722414d32a6f5f681bf9aa4743a45505dd264890564ca9adeb1f81857a1e5887 0x45e5a23ee9a92545419280c58510d29f353b255061cbe2950e148a8a802d5f753418e2084681f75d494b48f1cc24682a6d92c9e581445f0d8007e092c01c015fe7d8096850123d497e4681f75441c1b1ad450dfca7df8686055414b94815a127f2145106c61a84b006f1d0dbad86a05285eed92e300113945a9398270560c298 0xff1154486d856567c00ec48023f2a8f0329da159b038f57c1186bfaa8b532b252820bc00162b44551489fe09007162b2e070e201c067160e5e956739a978edaaf280f508a2681f4b1b7d5c652a9660001a4334a281cb18ad76bd201aa0b188483206e6a614e554312b41594062a8708a7440b0021606193c39381b7a95591940) (l 0x3479126d9416f3253e8a45688215967cd220f09f1e25a11e4fdc01062d832e195de58a80002938d09e258e082046143b365d0eda0ef000125033dcb5139621bd254aa7c38012d54d8d77129005d5ea887a6689b6d6ce51cd36b262c6caaa5d0e2bb42c2d5e26a857a7994e44462b2c60a21cc2b2d2822a568caa4d47a7680e3c 0x420b22e5cb979717a82412175ade2a47ad192505ad965659616595b0167342c1cbca07168c8096c1c388071200b0569a2d5161e553e8e4030bb490eeb65c8b8a141600c5e02e2a1888b51176caa555e85902c5690021ff75ea9d9394be5a019d55580644ca1c9c0dbc021b65447e0a1c48c82922d55539551a7ac724ad192c12 0x17ae89018318a8ad39a7d85ca37507ee94cb17559e8252e09d6574d5565855b9fd4219f5578a31510c03f981142aac70a60e0d17adc4b78a92ff56cb28acacb2c2cb2ba9f4095618ad3955f81c3864f0716160e5576825450af0a8b133c6b39a648bca043e556e073cc540c3c081ed44bbbbc75941df0e1182b6032b8c555598 0xcd9f55b662515ab039306c3e12e0639d2b74a9788d718808b4256702a8e553ee35b99640598361d1a0014c2860e1d6c1dd6a01f80cad961640b15a3e69780a89e54e27c02a768c8292c93e6a7958e056a0480fa93d6f3558ab5d2f25e5715c0206400378bc0187fc6820336d96005aa1508f0116c2db2a293d48a092819eab4c 0x4bb4d90ad79764ed15778a62460ea24b2e80e3df172f1624705e94b816b75ba6dd7e06709f15575957386cf0b7e3215aa795a3949eb79b8ae23003367c02025bc4b00039b25886ed0463858ba1152c52ae3314ba442ba88cf08cb470072e55be127edc9372aaf786c1d55f8970aea2c167003f6dba8b0118de2f02b9f6d00350 0x324b6b4c29b3e1c262500fdcb503f6abdd32a95e845d950f1d7601fe2f51a3615f824e092e25bad6f157896b651192b2cb0ae0acb2b4aaa4c81c9b6b4ad18a4092e36ed29cc81d4496820b1f11962b661b7c467a684f2a0e5d9e278951c849f9b9557bc363642b5e5d93b4071e588f22cb8638531230752af32a9e4965d10404 0xa6a5962183bec4a07262b560d920231574d738578bd20b1f06c9fd10beabfc7c157d81d40b0a60b0575462b7e0d80ea8f84b88700cec2c2c21075578be307368c54ba4806399d152f34762c6d1c05ad80cf9c179457aaf10508580b0b4386a80ced2e3d20eaabc5d2338024700ce489d11bacae9a838280572217c1cf0eb077e 0x61c572da83be29ddca010706b896f15ad96339596585705659598975338fa05b5a4992b404839320804b61b1aa07fb57c9788217a4d53800b28162b42090fbb9cd060822821aa3cca1becd1d8b130b1b3c6b1c05adb24ce0bca043e94140678c8e9a9658866cfbcaab6a112616765d1de18a81879ed44bbbbc7594b17061282b) (l 0xfc56edce204d4d4f2a7647aa46da50bd4c07a16700d857a7a13dab30012d9dee4fa56266c9d0a5e915b715973daa28ec17a970b1260059e0c9cf42ce057a7a13dab30012d9deebd2978295cda2561ee89354799637578948478c92da9b3f3aae45b96b3e2ab0b4eaa22dc224cb6aad545258af4df2ab07446ac0dd2a9955d650 0x5b95e316c0515c50a40073aaddca6cfbb4118e162e2c54382b9605fe0653b47a9558f83acd5f84d4e415c71aae4ecc0e01cf0d955ac26b2da7680e3714f52df811d1c84788f2367db856f0ed034dbfaa025dc91427302af038ae570ca18864900fedb514c23e8c344e4b77a8269d593949054c828bd90003c0b3f4ac6cac5c56 0xf6a39ec2954a29992b33376b6eada0aaf795d306c8096ab5565e56569f567150757c5b643992f49e2742ab614eef7a83272c456bce12e213578843072def504b677bceeb9173f295cf0746c8ac9c558c091d2e2135258e010e56460e84aec3eb9def0ea36fcc4da6450e9b40011e5beb5c283be7321646ad861110037f3326e1 0x5cac06aa229856bf6c5406dfad56b6facc2b3029a09494120baa14a5301d58165aad5254151bd529883ab462a0040bc22be8e72cfdd8e5ed46c8ffbad5b1448aa84a5150806a55a5d65e50555da2fe959d86ef074e0746023caddb9c407795a32b3751e81d4ee28b2b1a8f8562c9ccf7839f03bf09a805174575c4fa2446a3d4 0xb94b0f298eb502a1aa0ebc842db4b6f2ab4733aa5f7cf2a11449402ee1598d41952c7c9c024741a09514f4583566250cec6e921d53f95ba524b8a521eb256f12bc8b2aacc2a1100830a6c26655896e0053958551d67959ad62454a16502b6a09c4581bb56866dfca300b19dee95940832b9ea59bceea017915e359cd71f4acfd 0xe1d553c8e821f572961e55694042c4f7522b8f02a0ef542d4ff57cb6756057bc54025ffec72aaca4aad5cad4cd178e7b54b06540cfa2b9296e1598d653713c09d9f80ad63f15f151b1e0ae60adea7001ffe4569e05171a818fd54e6361cad2df0a19bf105b009e28a51a0a215052c12afd2b76b8b1d26c7252caaae27c9aae62 0x5f353b9cfe14337e20ba96ceac22f6013c46828854a5c14b04abf4addac3cbdb23c14160cc010ad6cceaa37e38ac71406304a576cceaf402a81c003f6e82e0f757615bb522b4196c0478150e99dea85a9f4a7fade2a017457e32ffecd43c29b5b8566350f36ceac1ce0ca819ee528462cbc76a8a2725045169ab8d49824c050c 0x115811090f774982e78f098d6575fa918bf68a2615e078575ae387b7b78a0679cab052bf6b07ad38aaa7d44ba17355cb587d4965b696aa53d560e5b89664500834b71afd8fd54528d05052b76ae62846ad8cc02a8e92a0e2b483ccc154ed5451ca07842cf8edb1862185774206491b41dfe1df6133dc060ab6574fab98a01fab) (l 0xbfab6f33caefbd47fb209f656d60ace700f92b60a577d39d3ea98a8a11d487924a8d73478ba503b40fecd947bf9e594db06b681acc63c2ccf2bc4f72281fe04edd657556fc556ce4096fd595d6de5ece4f55a7e56594d652dbc514e6353fd44c74055140e63c1ccf2bc2fac023db881604b30653b95147281e10b3e1da869f53 0x1336bf2514256fe56f63b761b2c1943c92561a2b770d231f2a7f2828b9165757ab6796207b797b35d0dab845e9306adf550ab6bd5001f889d4eab2baca6b296de28a731a80f31fea3b2675177cec7248990e275eea75595d5df599d458f178ae37356e6f5d35ea159cd8295df538bed0740d9490b1428786d292574a0768d947 0xba6a7ea897e7c2935bb4b9968428908f02a10d53f150153a94f0502b60d2039914f6583d4520996156300c20a0dac9ab0741b0c8a20449a81d78a1bb064063c48acda18b570ec0d4431a8619ce3b080ad9089d20040d40ff57064588129d41d87fae0c8ee58488a078019e72ac1eb4e2ceab33acaea8a2dbcbd9a37e572fc52e 0xd4320140d4530d01199941d559926a4a563eab705c141e2b1d05059781215db340bd00aa07000fc7247d2bb6a45684a8908f0304c3978a84414f253b150e574cfd54094ca518b7f5608554d58b32a8c4220900838a186c156c7232500cb087e05df4c541cef504570d4171d76432829b87db99f5317c02542ae20660000114ea 0x8ba95e314eeee287933b0b6bacf8a452c259ed6e859a94030d13ea844c05288a6d8746f900d68a102b64076e571ea216895a48398055c586458e11652bc629dc3c98bf5e8dec575d62c59ed66d50dd582a79c16b53adceb34aa0aa214cee859f14120fa96881d987a9afc4a83909901e59413cad7eb04aee561510b9c56e5599 0xc9c65e312f2839e9d639c48b91809312df382a93a6af75a2bf0722ff583951e4990e0166956c21f0b123c2c80430fb61d1c04121914c3456aa17f88452311ccd4a10af640476032076e6c8fdaba891d12a97aa296920e609572e49d2b9374c88cddd4ad15f8951490e4264478193d457582cdcad56d7d4e1da75f2861e322c70 0x4467dbdcb37a93732b9f1e754aba681ab467ded6b7ba96d1439c1772061f79aceaaa53b1c2888c2a46e6292597404a656bca67c6ecadf5cbcb69dd2b35a81fb118018cfe8808656aa5960c92f01091d14ada31c2b9b14cf072ae0589452a0ca914d6b33271978c4bcb45a80791b82a01ba8599f95aa77655655105562b5b2cc 0xa002da0b00a8532b15551e565b1560e55c0792419522c8c03db82bc3a57d2bbb178812cf2426ac02bcaedc03a2d957c57662bce2d12aa962716806403a575e3d9c8cddd46c8fda2686475293eaeacd17aba7502a8838c1b2ba33e4b622f54912f40d6520047a14d8067b71c8d2db7e9ee56c937abf6864561ab467028c23a8e0) (l 0x6c2c6c2f528966f9504deca01ba142253a846c750cbc443390c864221908d5aa09ab5402aefc0b03753e15135de53c0a4ddcd2aa33f06aa28a24eec351982c0a3012f662e572544e147012c0c8965808526ce4aa4db46d1f0a09195439222b0582a014fab74dfa8ccbe5413b79388a8d65e556929ad6cb856d66da0701831d4e 0x3894522566c0ca047eaf82425b55692007b527d2bd32bcf0b3702bb0b33030aa944189cb697155c3d7065891436524947a4505aabcb2bc73f88b14a186aa713084640068a8b2058ad024419aabc32368160cc1606259d780a81f08ca6b0e92864a3124c9ea1c0aa7824418a90446503ab68be9812964305dc8c3aa306420a424 0x15724b2c7f8844407271db0c911a7b1776336de22be30340ebe6e40408cd9afb88bb6541d9ba652a0e4542a8301db8b4432217776c052d95eb1a5be8d5ef9f2614ad920a4af6caf5c181fd52d8ca1836b7697283c8c1b808656c216e8e563a50bbd4a73d027047d916ea141bd697bebbf54038c869208cfea9367c834086ea59 0x255849f9a5b2bee7c5459d8d57e2522cf6d2dfcad90a7f4713f6b4da077d5f78462e0418afacaf9c0ecdd32950722a154180edc5a219115eb15f33644b963a5e8ca7f2bde82916c0b12b047811e2ca2cec6ab85fe77110778916fb0e92e582178740101dd8d81e495f47002814ca305e23a102bbf105b3721749491d2db4a231 0x42f0e80203bb1b03c92be8e0050299460bc47420577e20b66e42e92912658e96da51188ab925963e3911941ca7020a5e20b6368be81625618e11e04617f8b3f404ab84e0c440b80609874573c4967c0c857aac3a1d516bbdc8162651460e474ca5e24e9701742c7caf38b4402acb10d84acbc7255523aa0950a0b3a94ca20f5 0x970238a2453b91caa0c03f623110711941cada2fa1c0c71122809324e8e466457eea854917808f41960a8e97a314b7852c72ab57e12b0522d8162561c511e04617f95fb09096d4b830e92345da2e88d612229971457e66c8ff030416a147e2bee96d6ae240859fb32e026f49e0075b32079695cbb42b8c4162408817061d25cb 0xfd204b04d9962b8c2a048091b166faa9059703204416079cc2ac2d9f1d54013e63926a83bb6e5ca2c0b2c071eaeff29b03c91c08293aeab00d0f794cc2568c25cbc5a25ee14b2d9b9092cba4a449963a52c7c58da662df42851006236812b95ffabd5237753a8088b2049570662b457f62207c15616ca8c305f1a51b2e8a1e8a 0x7e2d626ccb06db905423c15f60b151845befe5461e22c4e294f41791dbab5ea89e349abc6a27564591603665875b1205c0b67c65d11aca651b0662c1723686655ea780b92b4b62115ff00c93164d5ae170081955c0187920480efca93baaaeba9440110103adb54eff0ab98557af26741a53aaa2828d4ab145502d41c2bd500)))
open T8 in private def ad1 : T8 := (n
(n (l 0x2c459d4a600e8065720460040786500042cfeab68ae52c272c232802c16d310a20b5efa0adb108702a30e7fe9608ec064b07c8ea0a16c20846baf4617fd42a883a5eb8338a004b91502937f3b0adbf8004c8ec2cb06fd0a80cf61188f3a64dfa076695055789c723a8e40504795b4cd92b2c5de70236188aa110c360581c07f8 0xe92c33121ee51d750e158a465355e29fc9b02a920003fbf951870002731c448b8c0d03aeb8338a41082ff0c1d0b4ff00206082d5572b840f1c2d0d2daa40a023c0ccb0eb6b0bc240000a82cc2394c82cb81905604438740eecb0ac7921885057d02bb638b3a95ef14cb91542d30232ae5368c098e03f500820f8258c8a095555 0xa41a45aeb0fc4ccc2c0c4b3e65875b150eba89020b2e0441b3731a12aa37c9fe5587618d3eb502dc8d0e53505830a5f91a005945057f89eba2455a9e7a0cc299b972929a90df064162b4a9909013a6586ebd9043838a20784892f510834a7a174a8152375d5c3f02f624b8341d1e4b500868057f97e56c038275caaa682245a 0x6a6c040000917148d80d0d2d6fd38a5220566a59410ab13c01022241625aa64ec00958f310f860801d8a82e80300006408235f1e883f09114ca30358e291b10a5b8a521c320a39b16245380680044ebacb08d99b038562b704085c1c01298b3fb015df5048b11cae79540082158863b0b439a156b02c48d00494d65b545915fb 0xe1059100a8e71d552880b11b48ca6abd66501981ad7aa318005596d0a44041985305803ab2b46c95b162b8c2220a0b34031a0e8021c70132286310cfe738972bfab5b08a3c412be12518c001aeaac0230c1d3ac1c3e2a5102c56c30641091e7460aac02082263839e270d232031d87f3310ade48b20180b15a606b5eaac530c6 0x665680aed7eac43f856b18cb17c2cdcd86dd805489cf9acf3cb40e932e9d5548663149895d3a168ee8d154af904a821b71e808fac9139b161f722962d840f2c36272e6bf6585c0f2cd76cd770097eab0604f83a703a3011e585c584d5921656e8c2ff00003382682ea941522c1e2a363215316fe0eb882db8b12a824819304aa 0xa64f3282e458b2ac050e960e5f480add5f22b8e355dfa50e15e2d12af42872a890bd4c0a6d49c423322ebe10ef52cb3cabe2b47abcea1c29c5020ca2b9658de8702c5d7e38c0b27013e567c2d2d2020951f149f52005a584ef8b119acf166600ab40576bf54d7f0d90e0593809f58d658ce00c80169613be2c4641ddd8363b16 0xb4feae1f83c9fe3baa5e41aa4d1cb1dd29806f49906b1cc0eb82c13903ac4691245c12181b7e95563e6a41ecc82b0220e611e54dd51ade958a96e8552ad7541febf58b7e8c57ad43c5681e81524ee68beea510a8532d13c83c7240a7e5ccb96944805ab2398140c73d0ffa89ca655cc11094d58446641ea57c951d57a15621da) (l 0x1c5518955f20e50436023eaa433126403789274b2a092c0f3cfaaf4e80b3ab24fe26b13ea890a090641468f6d06f1ab684783bf0b29dc58190b434bc80950ad84b5705a98f806097b53727806116439b2dab89641963fa5e07007100282048103c74809fd65b5c402d3d5220b5070b0948a3c0209162703bf4ee9e0280cad2c7 0x734043f2481c596459dac481e898130a818e85a7f8d605dd859e452075095c1602682c18534aeea3f9e02542b6129060d253027cb1584df9e944dd92289245c83dd7eb742d754dd41e2ac7e962df88df35320ac088398479415f9b7f7a562a5138f5a878a815a5e115f480add5f288fa540f3c110cbb00a91fff70ac54a8d62d 0x164fa7e5e8a773234282abd7933a0d285551a95628aa0705a9e7f5078e48105a964da005592e6cc67f12466cf65f7a260b25330815f8bbb81d4257ae10901990a8b3c0af55a5ae4988457fc2cbd28aca4a851c54ff0b64c560f29fd72304767a10b595ab4b2c4e78058bc62a5e0b929457864a4bf973faac932802092c8f4eea 0xb434bca6170080846eea15b096ae0b531f00c151897b412aaeb0e109838c9d3889b90bc439002ef29de0859633163721c4282b6ed2c6a52d28b4f6203d0012f9e8a0d2ad2c6a40107a60a8436c9af058e8cb0e00ebbc01a551477858cc0b1c85232c6a557031d887462a59462d5136747081a1dfebc35ac1c38aa7e0050b4bc 0xef022c920d511817a27105ca60018f4fae45830027c37ddd0760416b14d2d18a1e2922fbe27d567d512150a5c2a439c320a39c555a22c83048500745c00c59f3f0706121c30b019fe1e805945012029f542b13fb24afd69a59f929b252248be32a02a90034ae350d48f43bc48812e8d73eaa68ab2bc0efcb2ad0329fd5653812 0xc522a9511883057796618eb458ecd016f5c81565f81559565368c2ee0504361fee2655976198b2dc182948092e05c738b582aacfe01c86b2222d90b493854cc5aa9170c43e895487eae98190240e3757082c484200b25340660070450f9522e12f0b2cc1826c8b37044adb833740b079ac09ab3b0887e115f480add5f288fa54 0x9bc1d62f5105552f95cb0542f1ea1412a07458fcb33c6abc168ba4562f20590c6b3ac470514aa305cb2c7e25d2c4aa572546c17d5009655ac4360b32cb31c0abc58ecaa21e37132919b59dd72c9748c2a957011b05f54025956086c9375bd6454226da00ea8a6622ae72994d9804b6582a80716ac86a3a1c024d2a0e40f0a57c 0x5020a4e56085ad8451e2095f0eadb02f1042291d1846020638c140030442564ac6c7595946a42000e35c1a565c000c1278bb69f41564d0160532b2c09181cfc696bd4332e192b2bc07f8b9259a60791e62000e004385e46c02c6c34232be082c0ad70745104044120000103812549562523a5025b6d955869f89a0db6d76c9b6) (l 0x6494ab35c7704200132562b92ae1ca01813e0338e41bd8a7205441c49f7a940e345b321717e355c35447574bc652492d228b64a6a59598491e15e882a7ce56c51dafd37bd40632232b46680608b2585aa08a650a284557082c3b82229a80a8032c952c965f90c6591c0b0ee01c2985201d58005b4160c910d572c02fd01d963 0x55880ab9f405ab8d405401966a8c65b0d4054018b36d66a91bb16ae167eab87c040274ad9871b020430b27918f185064005b42902421600eac330a63401d5089b3b9052010e0e80e37147321646ad861110037ed02d823ce8c040cee99143000012360d00f80eaa4a53b80ebabe93a23070164aaaf56154b6366b9615ed62125 0x4215e090ecd597146a4c121000b01265c1c092a10030a351f415a720b59be0481906f6291988838d28005b40a8ab2680b0298d1a95868351412155c058330b2bacb5790aa05aa924658cc8b29abd40325c59755fe59aa02009f04f6781696b923d0213cc0000ced832e0d0b84538a480dac1eb84001830a88a03812542523a52 0x264d098403c4171b504a656be0339125643d901e18a4068008b3ade96b39c3f9d87abe448570bc58246b945313009abb058052680cc59c60080faf3a9e250d0e7bd40e8b2dba8504a0e04b6f866f6af217489af30560b4b3081d9e86b813a6c1e437d5302bcb32bf896c9255a314b664203384413f1a081500200053281f428a 0x98b4202cb5baa2a86c33359ee1356b24fbd4a9923fc94cbc6eab4c08c852187edcdc230197d12b4eb3cc010000181cdc9e454098b01a8c643cba52004267e05770428a014222f627100e3225ac4693313a9632aa82cef4a86810912940343adc02bc376dc14742011e1d66663c74d962382e597c9c38042802bb61d5795a8cd8 0x57082c400909f44330a60adb4e88c1c055cab1eafa22217e5ac4aed40026400af89a00ea9338c280683abd968215f850198598c30a823cb38ba8a2b29bc8a58b4a92390dfa4795b4311baa2186c0b0380ff5f162ea282ce6b55a3951287a20ea7331b4b202417b39d44f0195058659f601d152f0b4904532ada5b9168227285a 0xb19201096402adc8739a5627a80005a9208e141b8a55ff9c694c22bdc020000948541a9b4957c6820701d2a431690a8b59c4d44b0f8b0d81d381d1808f5a0ee711a9e239cb40cfcff468b15d228a54b358b338d5f00f48a2952cd62ccea4d16281e78005241dfb0ce453559fe625154af8092d12283db52685af852516b6151 0x7e207b5c53543ad80ce0624195c2a818480eaeb553551070096dae36a020d4dfc65d0a64798a121d268d604ff529134241c6708aa945ed8a80017995a8245c523635890d4555ccd66c2696213880583327640cfd34283733de9ae02c336fb43fd067278a12628c90584f39d4832103ce15718bbc02010af9a6c0882bcb32bbd8) (l 0xd5486624cba74c521655a46fa968babe08db4505416436b179367cb3b85b1a2a52e952e848398a40f2cf0287d4b3985d42bade5ac5e61b2d3a172b0b5568984af9c17bc8091e2dae0706211c47fde44b91ab456f4e20160cc81d750859d8d5782570c0185d282d7907bd2d0f2d0b1acf2ba8b633b5d00018c1734a924b166f2a 0x5b6482380d27004c8d6f05bcea7b3d8e24ce70bdd695b025c9173c5cd947231ced45d5c0807a440d6b49d560133a7b56250b67167b3d76b48c59edd1a2a8570c00073bbd40ff4e8199f285c5c0b6df80ae6ab9628c67200236644d9f80d74255004d9a42d1f2d1b0e4722dacfdbb581e8a9a8b6b79b8e4762d264097c2d9c2d2 0x4ec43d01d181d381ad6a38a1db1a400a1fd60cd3a1f29b6f811713a9549c1e194016933c08fcdd2e8b478b45a2555a86397f3f4b4fc27f978a5516735c6a11ea712e2f8b1f7479baaec8479969da2f5072e2d0e21bf3c4856493cb4dcb4cc967b73b4e8491e82dad177c08aa93877b2d060ccd001bc531216978b3f9b8d95fb3 0x641b9cb57cfea2013029a46eea35562d16a716a352a9a41a7bb7067ecb4f81338b148ba2d365ab6391c1dc8fbe219272650d19917d67d5a715986eb60e5cb55d4a211de42b04fc596971b5d2a9c5f0ef65a0c219a02b6c2b789059fc6b6e3864ab922ad5338c2b51b3f9bae04a41179713a9d8ad4f4482d0e21bd6a590ada412 0x1e2a5524721a02f896b380370a099336000dc98d18b48f152a920a0723362c52ad843e0eb8a5b3237f1e66a59fc08a070545eca091c2d5f7bc9403347616be4ea396cb64033a20e93207b604b6198c52308f481d56b19c15b186c4613ec8e39cae0aa071a3022c9ca847e4cb91247d83c1dcfa7e3b16b5c0b58c8c0b99d0f657 0x2af0487b931a0b6f31691e0c454ad6f245524140e4154ae966c823cc2c386ea8465a60b058bc0fdb08e6e1188510045ced584db1d3d32001322f880066c5085070fda01a1b5ad61f5cbb5822806eddef7263416de62d23c188a9de9245524140aa574b36411e720c2c383405f11a1b0a08f24c99b132574c01b9b4fb931a3169 0xed4bb406ef045c156ef52cc87422bc016e62ed0d0b04524102283d7080038381c5f00f71162a0004504950948e9495752a81140e050028bf207d10c2c8e058593c990001e6974b15c820cf94591809f5f1408a2000e050c693717e42bed5ca07d105920f20039c0f7c234c818c55120103a78115f8db2231040080002d2a650a 0x7c9c385fb20bdea8e46560133e5c996ef5019c1027d8362d5b82d462d3e2d362d4e2657d2cb4981e181cf81df5009222d162d1e94069ede054aaddd67e85958dacb8d868b1f9ff1629ab5f1408c3464eab5ddc1e485ff797822ee52a724e7eb82a9456b993c75c07bea114145f200dcc3426c00e1c403b8ce115aa82c5c54009) (l 0xfa2ea955bba1755e6195b16ac8008d86cfb47932e4ea0238203382c948488e223ac9d052ac28c48843318a40f2c395b0edf563a8f94611e82dad1779257257b7e5ef3511b68a0ac2c86d60d9f2ceef2040ef39517b62408bdaf1e03382c948488e223ac9d158504beaa92d83103b198391202f6dcac01dad7f16131a9eb5ec59 0x5da8b5c2c20b5128074230afe79399f0c4804ce5b3e000c0a4e87ca10e72b982c0ebc1481d6cd8aeb9a4018a00a073e3bfcb1511a2eb275001c1e49aae0f3d4a25b2e008b1f068ce941211bdd5c615ab8a6e4d9fac85293a01050c521175f206be3d2b0a3144c580cc6290b6f2d9337e96c7aa3d1a120e4af60f2c5a5c0e7c0e 0xd6c2584d432322804bd9d8f47c3f9c4902aa89aea5052a4d5549167b15462503d300a85b3aac389f793425c1d6b350e1732835c24b5c2c18a11039663b1ec8c6b83aca0a596b02eabcc0d594c22a09e4f47d21b6c2955da92d6ac05c8b55a0a506ba7d03574388b0966c3bdde74e2af93f8b7c5c180a843d4c0c590d62b5328f 0x10f12af4aaea5d096bb45d2c4902c09d514ded790049332bc586db2c90b6aa85949402d708e55cac1aa1decaa0b4700a9895292f4e9fc4d622df0bf60908d46b45aa54097afd576ba941b6c2940193948e5560b55b7c506a835c3808a59b511e916d383bdde74e2af974a9fc4ef16d1aa958ceb45aed7720efe2752a81eb39b9 0x235511817a27105ca60018e20786fbbccd31aa965921bca472120231830bd13882e53000c70582dddc32925abc592248ccdf51adbaf8172a918d2124e93947a274a49150883f0a5566f7506b365eb9517b7262c1ab1aa964481206481fec1722888f35649ac379b0ef754aa3fb21779a2c57e2eaaa9782affe12b0ead76ba0aa 0xb946abe323a5a69193be710f494c5af8135b72ec3502dc6fdd3ea24026b117b718082d040056ffeb558516ab50e1742884655f4f9071905a2d66e18076c464fc9813328fbb2e941685b18484c020938c81d750ba245fec1f1836d810e2dec2f6e0946b7d50a16782ca2809057dbc5b5c2c9572a5abc56a16d026525bf94a2c9 0xa215b667652bff87282ab69118042a10f29d74b11c32a491a94045015402598017a118ee28e542835484d4145b0d8eb0c290469501d401501156d7a2950a0d5212504d6b30ba8e406500140350b912094c1eb8bc024b5185946233afe40250617125d4a44d022b5b2e8ab552d240154615348520907cef49132d3487a2dab120 0xadcb04bf291bdd82bb9e105088bf8b855432ad78cad92ba52a55e071822d25b8e1e82107cef491629feeb70c27f8a42fdec78cad60aaffd5eb7926d55b7e0e0ed7f9025f1300941d70495960b2dbcb5da812bf1019cb218fefb8ddcb0d2d62a5118d7ca35a802a01ac385b767b962575b6e1e942ea5adc0c285088b8514bc692) (l 0x5a254daac92be4fc211ec9552bfc605e8bc4c04610b7f0b7720eaaf50bd78c9b54bc4c03ffe531180f7d1e2a0eaaf59b55924fc211ec95821c1ac138ca81370dbf672e4584ae1405b9aba45503603d300a9e010db88e29510031023e90285749d25516e786206c6a82eeebf412bc76a2305ad905b06542e471d92ba52818e0ca 0x65dea5900946c501140751e80f6c8c20d92cab759abb49902c088c41ccb2c1f38467a438c42291e949aabd4624daad50b2e7e476a01095e2302267783d05a40f7cb75d1e29e2ac92be4fc11871c78ac90347847b998fc694f08c6dc4585ea6023085bf85bb87a55ea2d7d36a85e8bc4c094cfff77108cea51205ba60b957eaaf 0x1c07b5b303d29e60a2ef280e5c4c0d58a006a8241d56fa51d1411503803282c1c54660e0b3406f5a953fc648ef202416e2307362f0311890d2c30b0ea9a7130881c06571204a804a032c2ea142f2598c0c2e04c205a810a54afe634a07ce16002adf1588a24fd9809d2ddb03e3696a0bade6bc586d6b25c4c024120eb44f22c1 0xe045edc616bb790203c36db5cb4969a4b79d6dad9aac1c5d6ec36de893f9ff3152cd6a1bee9a5272b8cf18051cb78c9162decef1d943d172b77de40ba5912db6b66ad86a89afd50870495960d60d2828a08280cf8981eaaffc58b6828faa09a822a0da82aab47ab2a092a37e167935f5e2e00ae106956a70a162f70015e00f8a 0xf305088b6fb6296c0ed8187295e1b16f7813d8d9708f6856cba48e6d13899e6247824acb04141a5019c0e3c58246b9452d254495d889966b54082c075e5bd6801132868a5afc5b2981315a8489005cbc84a65d26400ebd03a2cb6ea141283812dbded5e409d2269c6624ba255dad4d1748d5dc16aba04e81f186fdcc0891d128 0x9e05e45b9872f7793f22307368ed7244416cbc2a4620808a5627531b623dd15fe488401c62750a05516ffbb34916ef03cb81cdaac1781880d6b7ec91696ecb63932ef23e52d6ef49292a84c9d8706a801fd9aac16ad3868f4f0a22c03d9c5cacb61b2b56ff67c6c6df823d9873cadf76349227224d594952dd95bf16c716c32d 0x513c1965e4904de46c0ff2ba03c8be710f2c8325e0dac62144b6409aa20e79717c73596082868f68280ced9ab4f152cd6ac579128d2a8a3bc3e1118d48620800d8d5016275de47076d81fe520b835d0b259c55bcae59178188201114798996275c596c159ad509db81b7815fab4b1a11e8e0d82a772215a950d0bb34ff25e57e 0x52109f0188200a2496b8f176928e6265a28814490a556020a49fabeaaff96442b84c051cd701f19c65c6b3004f40bab7eea72c34e1a2828a0d282ea06783c8135469fc21d3c2decb83d6da8a5129565b204d51073cf0721813e89abc81104807fcb25c16afd16bb2e0703574585c06f483ea84be544c0bab7aeb329bc80dfb35) (l 0x792ca604d553f04f6b4b56551bf28e44a1b26b5365c2bf20eb4b1b296aa491e88c2c8962e79ad4b24278c012922e9321f5412d81eda20f6b86930965c67902d6682d0afb6b9692c4cbc300ed9e45bfaa23d1f65912a30a6b5acb0d1cd97b6d78ac105077c83f96033eb4b1b2daab1629aef61a82aaaf7b0452aff8d287d5a283 0x5e0dac6208089d63652d5428036ae1f926bd5afd7255a495884095d60a8b285ad85ab88dd83d30faa1d7d5c1f54adf21b62022751c85006d5c3f18565c4451a556020a49fe44a1b26b5365c38da2fe24230923e15013536bca60faa59f8d08900faa9578cc8545abd4e2a04d41cf94c02b922f00f5c20070028aad38c786524a 0x4ec152f9cf28338cfe0c0105077c8740c3c0df96a8c5412a54154400ae1f184095c73ab2a0ce8704320a96575968aa3a9f9220ebc491823dcee970d8aa2e17538b4da8cbe314abbce200ebe9c5b0545a7b8239441cb65a32c1c039e16a1f54aaf049e403f030092abbe1988c097b6d4aaca324282aa27f80cf692c76a0aa8a1e 0xfa886b307d43363a84492d825c2d806c1516b616a60ebf8952f0484bdacb861009483ad286830c4b1b87d50ebcb6586a51967c0a2871c40faa207962b02aa26f812e2caab83ea95be5900ae2b280104e5e0b89d9aa98a8b17a925a4d45899724ff1781e80d0e0c9e4824500349ada5bfc00a805c46250ea953ba81b5281c5df9 0x902963ae3320441f4c864d207b8840379309a47217bbec84a19023779a43074c966f1c52a7a51042a79077e7c50b142251c9a4a30ad502b4ba11e0917364c3923e3a386445190233fae2f04aa790c3f5f54aded231309640652c946f2c6200020524de008147228a07d4620fa07945218a8057aebe51cb89e110cb26010c9460 0x66b16b95a82c56b7cb5f8e2816ffefb518a082554330a563a55cab8ead3963ea1031cc241348a4922c3cb94b1d71d82c558ee6a3103dc30f008044c8a40251088a4124900852823544805f659e240859f89209c4b2d6fcfaa192b66448dbeb8dc890addf25101bc0201bc984d2390bddf653e289432046ef109a43074c844587 0x25542b15c9fee1100ae4420638641229988c452010adc06f04d46229010172ae4420e780506f009512b154a64022104800a7954805fe08d34000b1510f015497da6471d9730ffc41f17781bb0c95b87ce96528101bd71f97220780e7052ad578 0) z)
z
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 31 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 31 (BR.at allData 25 1023) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 95 (BR.at allData 37 164) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 159 (BR.at allData 38 109) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 223 (BR.at allData 39 62) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 287 (BR.at allData 40 26) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 351 (BR.at allData 40 993) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 46 415 (BR.at allData 68 952) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 37 461 (BR.at allData 99 276) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 31 498 (BR.at allData 129 131) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 64 529 (BR.at allData 153 380) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 56 593 (BR.at allData 170 801) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 28 649 (BR.at allData 200 370) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 29 677 (BR.at allData 231 124) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 15 706 (BR.at allData 249 922) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 9 721 (BR.at allData 279 513) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 30 730 (BR.at allData 310 250) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 17 760 (BR.at allData 338 14) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 33 777 (BR.at allData 368 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 21 810 (BR.at allData 396 768) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 21 831 (BR.at allData 426 956) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 12 852 (BR.at allData 454 1000) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 37 864 (BR.at allData 480 295) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 32 901 (BR.at allData 505 997) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 64 933 (BR.at allData 536 614) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 2 997 (BR.at allData 566 387) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 31 0 0 0 h c0_ok
  have h := step 64 31 25 1023 h c1_ok
  have h := step 64 95 37 164 h c2_ok
  have h := step 64 159 38 109 h c3_ok
  have h := step 64 223 39 62 h c4_ok
  have h := step 64 287 40 26 h c5_ok
  have h := step 64 351 40 993 h c6_ok
  have h := step 46 415 68 952 h c7_ok
  have h := step 37 461 99 276 h c8_ok
  have h := step 31 498 129 131 h c9_ok
  have h := step 64 529 153 380 h c10_ok
  have h := step 56 593 170 801 h c11_ok
  have h := step 28 649 200 370 h c12_ok
  have h := step 29 677 231 124 h c13_ok
  have h := step 15 706 249 922 h c14_ok
  have h := step 9 721 279 513 h c15_ok
  have h := step 30 730 310 250 h c16_ok
  have h := step 17 760 338 14 h c17_ok
  have h := step 33 777 368 197 h c18_ok
  have h := step 21 810 396 768 h c19_ok
  have h := step 21 831 426 956 h c20_ok
  have h := step 12 852 454 1000 h c21_ok
  have h := step 37 864 480 295 h c22_ok
  have h := step 32 901 505 997 h c23_ok
  have h := step 64 933 536 614 h c24_ok
  have h := step 2 997 566 387 h c25_ok
  have hlast := h 998 (by omega)
  have hzero : multiLits.get 9 998 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107H3R1H1R2H3R1H2

open OMA.E107H3R1H1R2H3R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R2_H3_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R2_H3_R1.H2]
  intro g hp hno5 _ hno6 hcent hsplit hsub
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g := ⟨hcent.1, hcent.2.1, hcent.2.2.1, hcent.2.2.2.1, hcent.2.2.2.2, hsplit.1, hsplit.2, hsub⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

