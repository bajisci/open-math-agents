import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R2_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R2.H1.R1.H1 (g 5 6 9 = false).
-/

namespace OMA.E107H3R1H1R2H1R1H1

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
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = false ∧ g 4 5 7 = false ∧ g 6 9 10 = false ∧ g 5 6 9 = false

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
(n (l 0x5f7be087125575f2247abdef460d49a1a7245a7eaf7a073124a7aaf351827464609d161a72488a1cd1a5c789b979e2b401237f97deb79183725971e2ad5c7a6b46095199fabde67ab2f55c7a89571ee259fadce4a0d5199eadbc4a0dd155b7a894a0dd1a3a7468 0x861c8d54b5a699fea77a7da9bc1eb37bd3a5849979eaf65d76bc0deb3bd5d7b890048de92a3768975e2715d7a890df37bc123ade461149a2a7348a7eb37837adef0048df608712357225ad9eabcd861c91a7da8bc975e2f207312567eb37a5d78ab829c48d9faecd 0x48deba3b758a979eb347abcde05f37be5e789d0049eba3ba468048deac123acd1e337be1a72350deaf7a18724500deb798dab9c8a9cd2407adef04df7bd18342605eb7be0a7125975eaf01237ef975e2b25f7bde4ede51a1a32570deb3787bcdef01f37be5f7cde 0x821c49907132457629b001237c0049fbc07acde460dd158eab9d67f36fa7ea9cd9faa2f407abcd08df7bd063412869c9618eac9d571ea2c37abcd09eb7bd8dac9b01ef37878bcde41c8c501237ad8a9cda108231467ef7380127ad0049f7a7fabde4ed69255d7a6c 0x48df93b784667efb359fbcde979e2f47abcef57625b0013ade1e2f7bd1837240eaf7bc17abcd572ae24127def575ea320a312457625ae2a73589ff6f398ead9c0048ebd081324abef3799fcebd869c9241237af8ee92261a32584a961265d789b63ab66e2a7346 0x9ffab367fdace00495e97dab8c0048dec01258a09eb37a3b748a575ea2e5e7bcd04ef7bc17bdef8f2922d5e7c8d4a915a18ebc9d00495fc27cdef08deb7a3ba5898a9d1a27ea8cdabfaf367fbade458d4923c75ab00df7be7edabc8a8d1612a3748420d0493c5a49 0x8f5eaf0013abd00495f4237aef4f1e12e187236979e2ad2a35680def37c3bcdef004deb23ca489532ada67febcd53169ac0137ef8f1d2ae3ba4694a8d524123aef97de37801257c005f378013def4a91da15c8a6b0048eb4137ade9fef37a7ea9bd460dc9a3c758a 0x4f37be3e75ad8f1e2ae3f7ade00f37bd8eadbc048f7be2b758a05eb3780bcdefabf6f395dab6c0deaf3a3ca589005eaf61a7348049eb7a7facde9ff2b7a1a72468f5d6ae08712404eb37803adef9ffa3359faebc048deb0137acd04deaf5083712048df380127df) (l 0x49162a1a72684a8dd18027ade0049ead4c5b69004deac37bcef00ef7bd5e7a8d579f6321b32575b62af15d7a6babf2f7a3ca78b0eb37bd4b58694ad15a5182346869cd60127abd048eaf58ebd9c575ee3108174686dc96a5e76cd0049eb23db7ac575edb23c748a 0x4f16d263c758b1eaf37c17abde004b7bc027def0048ead08234653165ae5e79cd09ef37a5e78cd00495f98fbecd53569b21a7349420dc5013adef004deb4017ade8fb5eb0017cef4ace9a53c5a4b4ace9a0012ade8f5d2ac01257b8ae96240127af821c4d40137ae 0xdeaf1162534979eaf11a274601eaf7827abde4689518127acd005eb362a74580deafbe5d79bc46895211a25684b1ed6003bcde86dc91407bdef63ef3797ead9c9fb62f20a12370deb37c123abc9faa2f023acef52e29a55c7b8a08f37bc1237de006b37823adef 0x8df378127abc418d4480123ac004ab352b5a4986dc8d423abde8f291a034acde8fb1eb417bcde53169a43abcde9faaf355d7abc97deafa5f78ab979e2b25f78ae42049199fadbe460d51a7fa8de576b224037abd979daf60a7135468dca18ecd9b0049f3427abcd 0x575f22d1a4728048eb7c01adef41848d23f7cde831c48e2c75ab08deaf53b5849005ef796e7acd5762db15e7acd048eaf803acde0048eb92c5a498adcd680127bf0049ef55dab8982dc4d63da48b82cc51e3eb7ad0def7bd6e8abd97deaf13d894c0d22af55e7b8d 0x496af4012abd979e26e0871460048fbe7fe8bd00491e92a35488e9d1a52a57680048f798eabcd97deb3a3e78ad5fab62d3b7a58420dc903489cd06f37be5f78ad67f7af13d594c57a35b15d7a9c4f1e92d3c794b4ede55a7fa9cd828c51d5e8b6d004ebbe7fa8bd 0x48efd08134608deb38017abc5356e715ead8c00deb357ead8c8f692263d748b8f6d22417bcdf04deaf0013cef97de2b23da78b0d22b340237ef048eb397eac8d82dc48d2b3769460d490137cde8f5d6b01237df46895263d758a8b1d62e3dc7ab0049f3e0a7126 0x9ff63397dac8b6bf3af63da5895fab66e1ba23746d1ca15e8c6d420d4480123cf009f3792a38494184c910625130049f38013acd2af37be0c71258f9d6323e758d8b4d6ae1a723808deaf93c78469fea2f813abde048def99fadbc08eb3792a35469fb2af63ca46b) (l 0x81cc4998fce9d096b7be1c725a4f561323e7abd0d6af7a3ed7bc0d6b7bc027acd63ef7393c584b4144c927feabd468d4a12a374596dda68037bde0048e6801248a4608d155eac8d53629a54d5c9b63eaf794d8a6c004eafe3db48a04ef378013bef86dc9601237bd 0x575ea6d3b59465bdeb7834adef0d1a2ac0137af049eb7e2b748a006f7be5f79de67eb2f97eab8d4f2252d083745048f3795ead6c08def780acdef04df3bd2c4a8b0d2af7a2c37ab97de2f63d78ab871c9612a374997ddb792958344689d20037abf00deb392b3768 0x831c4d5062314049ef365da8bc08eaf362d758c0d6af3401cdef8b1cd6a1a72364f2ad261b723a8edd1a22a3468009eaf8137abe049e2692c456b0d1a2b14c8a69048d5f823bcde08d6af20b3124004af7a3f7abe8adcd622c358b4689da00123dfa7eaf354d896b 0x57ab62d8fcdbe97deb350713260d1a2f67fb8de4f5e9316d7abc67eaf355d8c6b576b1ad3d784b579ea74123bef048ef78123abf06b37bc378bcd0deaf7c0abdef576f2263c748b9fea33803abde8ff9f341237cf460dd195dac8b4e9611834cdef9ffaaf1081723 0x4debbc017abe8e9d6251825360962af837bcde829c9612c3a698f9eb367ebacd008eb78037cef575ee2a3f7bde00eb3be2e75ad8ba9e350824168b4d16a2ca5898ae8e2402adef4208c58237bef08deaf10812360de2f798fcebd4f1ed615e8abd4ee2518348ade 0x57ab6255e7d894211449182534575f1ae2c738a00df37a2b7348418548c123cef8b5d6b20a73584ad69a63f7acd4b1612e2d758b829c4a22d75ab868c9a21d725a04aaf34125acd04b37be1c723563f7a710a174642849180237ae0aaf37a3fe7bd576ae327eb8cd 0x53229ad5e7dbc571ea6d3b7a59874c95d1a45288f5d62c03abcd86dc9a8127aef4f629313c7b46a7eaf3a7fc8de8f691a23da4699ff2f7a3ca4694f5e1313c795606af7be3ea78d048eb3d3cab46049f3791a372908eb37c35acdf8f2962d4b5a68871c9154d5a69 0x4288d191a35468ff9eb53c894602af378378cde86891613c594b8f69e30127abe004eafa3ea7cd04ab3793c8a490d15fbc23457e08df3bc02bdef832cde92c378941c8c592b37588faa7343489de0d22af25e789c97de2f94c586b468d5a00137bf575ee714d5a8b) (l 0x49ef13b5a464ad29a60c31244a9611a1c728a4ee29240137ce4a960e60a71584f569252d5a49829c8d51a27354f2292e08723563f7a6c012aef8f5d6311b3a288f5d6f13b5a488b5cd6a2c35ab0048f353b5a694acd5252b58494f56d2479cdef86dcd60237acd 0x468d0992a34684204c993c7b4857af67108342657ab26d3b7a48049eb3a2b74688f5e2b0017bef86dca281237bf0d62af67fd8be006f3799fabce004eb7d3dab4967ebaf56e7abd97de7395e7dac57ab5ae7fa8cd4b625319facbd4b5e1323da58c57dfaf40137bc 0x8b8d62c27abce8f9ef362b358a8adce2a3f75ab82dc494235ade0962b7807acef004b3be3fa7de4ace5163fa9de08deb7d1a24684ade9221b237a53569ae3eb7ac579eaf4137ace05eb3bd4dab694f1e9655eac9d8f71224013abc575f26d4d586c535e9b15ead9b 0x468a12401268a8fa96f63e75ac875c96e2d748a8b5d2320a71469769af18fcd9e4ad691a2e758d006af78137bde8fb56b023abdf4688d198fbd9e875caae3b758986891a14c7a6b004aafa3e78ab4b1e12d2c583b0d1737a0b735a0d22afa3a756904915f83457ce 0x9ff62b15eac6b8faa2f53d894b8f295ad3d7b464a8dd61082714875c8ea2c74588fa9ef61a33574acea252c3a8b46cd4995ebc9d57af2352c378a9ff2778027abc575f2294d5c698b1d6293b8a468f5d22a2c748a049ef790625144f5692d3c694b4609cd62c7358 0x4f629254c5a9b0deaf3e1cb37a576b26d2d456c04d6b794d596c52d6a251a4829468d4a434bdef86dc9240137bd53a3670137abf8fb5eac346abd82e84dc3489bd04deb7d2d583b86cc96a3da4bc57626f15e8c6b579f1b52b784657a29b55d8a6b4f6ad197fcd9e 0x4f1592e3a74594f169a52b378a979da3035acde8e9d1603457ae0d15efa5c769a8fedf7a3db46908ef7bd2c3b698a14d18037aef0048e291a23684691da10a2416828c4a12c4a5b09eb3be0a312708d62f11824368b1d22c258abd08deafd4d5b698fb1eae3cb489 0x4f571263fe7ac0d737bd7fae89829cda22e758c63ab2f52d3a698f69ef15ebd894b1692d8facde4289d1a5f7abd46c95212d584c15aaf78235abd8b5ceac1237cd08d1a290523148add160037abe8ae91a12b7a595ba2f350712450de2af81abcde81c48d65e769a) (l 0x8f6a2f17fae9b5f6ae723eb78d048ef363dc78b004df7c358acd04eaf34358bcd01e2f354c5a8b8f291ed1b35284b515a60a71385ff3a757ebc8d0d2b3bd3d7c4857a25b57dac9b4b4f1614d5c89468e0992d4c8a4a91d612a384642048d21c735a979daf12b3a49 0x976e2b20b713804919e81789ad82c4dea0a13790491a28127cef4b560f027bdef049eafe3e75ab0d62b795e8a6c0d1a2b63d74588f6962d5e896c006af361c72ab048def21d728a05eaf38017ace5fb366c379cde05e26ad5e896b57a35ad6f9bde8768a253d795b 0x4b1e55a0a21378b695a4037adf8b5d62a2b74894b4ea2d2b7a494ede9197fcebd04eb3bd3d894657a72f53c7b5953a2a74017acf872de252d456b04916ad7fde9c5ff7a6d083416004ef795e7d9c468d0a14d5b894f5ed641245ad579f62d2c45694f5e96e7fb9de 0xeafbc27abef8b1cead2c3b5882cc49c0237ab82c8dea0cb1270d22afc2bcdef8b6d6b0012abf004962e2e35ad8b8deb61823468fdeb3a2e74ad8b1cd28347ace00ab3792c39564b0e56d0827458b28e250837168b696252d395b008eaf403acdf4b52a2c012adf 0xd1a6b83459de8f9d674278abe0049ef8078cde09e33795e9bcda3aaf352c594b4b0e92e2873451e2af783789ae576ae721ba789005e26a3ba7890de26ae2a345704915e80123ce4f1691a5b768a8e9d224357cde8a9cd155c8a691e2b3797fdeab0d15eb034bcde 0x4eda9253d5a6b4689d265da68b831cd692d584b04aaf792c3a6b4b16d260a14578ae915e2dc4578b71eae3dc48a8f716ac25abcd4f5612d2d5b498b2915e5ca69b4b569a52b5a48096af7a2ed5ac4b169a412abdf869c8e4017bcd09626ad3c7946579ea256e89cd 0x8fe9ef52b38468fa92f51b38464ad29a12b57694ad21a57fae9d57f3a763ea7bc0d173be7fa8bc8b0e26e3f78de4b11e2802cdef8f7116a7fcabd4a95e261c32574b532260c31470496b793a68494f169ad2c5a6b871c9a90a17234285c99082713468e12401457f 0x4f6ad312958465fab6f16f9dce8fa9e74023cef9ff22f8378ace0de2b3d2c8a4b57ab1b53d8a4b4f5652c78abcf9fee2b17ecdab8ee95a10823454f6b12d6e9cbd4f1e56e3ed78c4ad611878bcef01eaf3a3d78bc4ad60d97faecd4b4ed612b476904eb37e2b7469) (l 0x8fb51711b78244f5e92d4d5a9b4ede9261d325a428509a1d3457469149a3cb4695faf670346bcd04def361d73ab0d19eac1789af86e8e262b736886dc9e92dab3915a77bd5e7a8c8acd160378adf579f5b15e8b6c05e2afe1db25a82c48e878abdf9ff6af27fd8ae 0x831c5ea0cb17a870c9613d7c590d1e77a7eb89c579e9b64d78bc536adb24d79bc63f7af27fe8bc0491f793d564c464d4995d8a9b53225ae3db45957ab6703589ab86dcd151a37264f5e9654ead8c4284c98134abd420509a1a348992dda2a3da45c0d167355d8a9c 0x1e2b342358bd8fde2b401258d8b2cde8356abc5fefb361c325a57a26f43458af579f2755f7e9d57f7a6d4d586b57dfb354c5b685316e254e8abd86dd5a54e8b9d4f1e96d4e8c9d97de3381245ac8728e24137acf04d16b03459bc0d16afc59cdef576326c0137cf 0x8bb5e321d237a008deb4023acd8b4d62a0ba237008debe0ba1278b69e261a23798b68e250813454b1e9602acdef01e2b3d2d3c59831de291a24694ade0d23fd7ce0962b34278adf53161a62d738a8b5d2ad2c7b488b5cd210a34128fdeaf55d8abc8f5da6a0a7129 0x9eafc07abef8edda2a2db37a8acda2a0b24578b6d6262c759b832de262db35a4b0eda12d3b8982dc9620b723501e2afc023aef01e2bbc078ace0d1ebbd2b79568b28de4237acf008deb21c237a8329e2401289a579f22d2d39568f6a6f11a47690048ef62ca569 0x8a9d5a63ba457571eda43457ab571e1ad17234556de9a65c769b0d15f343457bc9f2e26813457e4b12e263fb7ce0d62f7a2c368a008ef7a2b337a08eaf382358ce63aae712c4b8a5356db23b7489576ada12c3b8a0962af23f7bcd8b9d6ae3e78cd08eaf3c27abcf 0x4f1e1143569ab4f6ada4078abe4284da65d769c868915d5b8a690de26f813789a049626812459a9fae734178abe008d5ee7eb89d9ffa2b4789ade4b0dda22ca46808d15e95fcd9b8a9d62412345753169a11a3526008d5fa3e7457571e9a67dc89b9ffa26e2a7469 0x496b4345acf976a2722d735b8b5d6f12d3a6b4ace91a3f75ac4b571a15d7c6815a2af63e75bd4ad61a55eac69877096a7fc89e830515c0125ac4b569ae1c77ab86e89612b37494b55da50a134686dc8da3d74ac82144996e9bcd0d162f8278aef8fa915c789abe) (l 0x9ffa2ad3d684c4289cd62c38ab4ace9211a58248a94d212b6a3946560912c6a49869cda21c7358048d6b52a58344b5712056abcd08d6b365e76ab63eb6795e7dab08e2b3401457c8b1cda92b6a4881cc518023cdf9771aae3da5bc4b16da52b35698b5d16a2d7569 0x5febaf60ca1374ad1da25e78bc8f9e2f43abcef8add62402abdf8a8d19e3fa7ce5fab2263fa7bc0d626f21c724a004d5fe1c738a8f1d1a95d7cab8ff1f792d378a4f5f1612d7c58830c49e0c32478f1deae1c7238468a0d92b8a499fb226d2b5a39005f37d2d5a4b 0x5e2bbe7fe8ac871c8e92d784b048e2b0178abc0496af01789bd1e2af38178ace4b2252e1ba2894f5ed592d785c8728a252d894b42049161ca2378f695a23ec78d4b1e16d2b78454288c512d47ab4b2ace51a25360d22f34278bcd004df34178bcd4ad5e252b4589 0x4f569321cb25a8f2d5a53cab69affb3793d7b4c4f5a9323da46c005eb7e3db58a57aadb19dabbc8f69271395846048d6293d794c8f695b12c894615a2af23e7abc5ff3a252dab499fee3395e8b691e26b38378aef8f71160379def4b1e52e1a32895faf2253dac46 0x9369a2d5fcd9e9feaf367fa9ce4f1e5155fce9b531626d4d7abc57aae314c7b694b15da43abcdf52de9a61b738a4f62d193d5b464284c911a352486cc91e1b347a46920991b3825535e96c1789ac0d2af365f76ab53571ad2d8a398adde261d728b4b22ce63cb458 0x53625b14d5b8c57dfab40137de0d1a2f15e7d9b048f37c1358bc05eafbe3db45a0d166f403457d004ef367fbacd004ef7c345def9f722721a34585762e721d734a468d1a10a342686dc9220b123704d6b3417acdf4b129ae1d724a53ab62e3d748c004d5ed5ebc89 0x57aae754eac8d4f629a4179bde871ceac078ade4f16d20135ace004def93c7a58005ebbd3c5a4853629ac13abcf4f1e914013acf8f711640135ac8770de93d7b58536ada21cb358829c9260cb13704916313d5b485356eb21b735a5766db12d5a6c57f7a71081724 0x4b4ea252d478b09eaf7c027abd8688da63c789b8b5e2b23e78ac8b5d22d3c8b4901eaf7c0789af428dc4a2d745867ab3352c5a3908d16b52c893b4ade8da2b369a9f2e26c13abce004eb3a1ca3790d2af395eab8d5fefab15fac9d972da2a3ec457979e6f43458ce) (l 0x4ab3c023acf00deb3c347acf00492691a23570d626be2d34ab8b6962e2ba4588ff5eb23ca4790d2b37e2ca4588b4deb20a3479828915e0a21274ede1152d79568b69e30348adf8b716242589bc009eb3e2dc78909626bd2d3c894288c5a1d238a4b4de2e2d38ab 0x8f2d1e801247b4b52dea7fb8ab8f6d1e91a48698fedeb60b347a4b5ee280138ab832c9ea3db5694b4ee2a3f7abc4f1ee2a3f78ab976da720b71288adcd292d3b6a4b56e2a0b31258b0d168027aef0962778258ace008eb3a2ca78b8fea7363ea9bd4688d622e759d 0x4915f41789cd0d15f7a7ec8ab004d5f92c3b590d2afbc023abc8ff1ef91723468b8d6ae3fc7ae0d62b3a7ec8bd8b0d2ae2b345a4ace9622eb7ad00def397eacbd4ede15a2ea58d08d62f82358de009ef7e3e758b979da2d3d6a49008eafd2c3b890d2af3c0123bc 0x8e9d15d2c4a688e9115d2a3769091a2b22c345704915f27ec8ad9f722697fcd9b08d15f03459ac0d15f3d2c5a46004d15c02457e4a8d5a403457e00515fa3b745a572ada456acde8b9d7352c584663f366c2789bc9f2a26c789cde5f2ae240124579f6e2711a2369 0x8ee91662a35698a8d1a62a3459869cda61a325985cc91528375641448d0347ade0d162683457af08d166823457b05e2b7813589a04915ec12359a048d5ec12357a57ef670345bde0d16af8345acd4a915a63b74584b1e1163ca4578f291662ca568428495c347cde 0x632ae6c35abdf8748eae1d72584f1ad213cab484b2ada45abdef4f975a61d723500491fa3fa79e004d6680789ae1e6f3795e89cd4acde24258cde5faaf361a32385b2266c3789bf091a6ad082746579ef34249cde04e26fa7fa89b9faa2767ea89b975da6e3ba569 0x15ab7be5f76ac8bb56ae2ed45708d6b7e3d789b831c8d60721468b1deae2e38ac8b4daae0c73584b4f1aa2ea7cd829c9a22da4574b1a1261da25b04ab7bc148bcd9771a2a3c75688f715a22d78bc46c9d213c58498b5d2b22dc5ab8a94d192cab49871c96e2c735b 0x83048dd2d478a00491f23c47ab8b1d5a63dc58a831c4a22d78ab4f5722402357c4b5a0f14d5a9c871c9ad3d694c829cda52d6a3b0496b395f7e89009ef79082735418d450057cde8f722ad2c683b4f571212b683946d60921d726b4f569a67fd89c4ada9265f76ad))
(n (l 0x5faf2761ca27b828cd5d2c378b8f9d6f23e78bc8f1d1ad7ebcad46d609a0a7148829c4921a326782851a14dac8b9feaf391b4a280aaf7bd3d8c454ace1a63e745b86949221c75ab4ad60e54d5c684f5711a3c74688f1d5a60c2137830c4ea4dc68a57ef67a3dc45b 0x5be7b343569ae0d5a6be7fc8ae05e2b3c3589ad048e2b57eac9d420dd192b385604aafbe3db4684f5f1593dac565be73792b78564b5e16c2569ad095a6bd07234542848d0258bcd4ed611a2ba3588b28e2d3d8b4946ca0da2c738b8fe9ef8127bdf579f1a67febde 0x48e2ac1258de4b4ed312d594c5b62a6e7fd89a4f1651a3d769b8acd1a43468af091a2ac1235895faf6b23ea58d87688dd3d795657a36f20a1469870caac013cde8f5d1a22cb45757af1b434bcef4b6292c789acf0de2af01258ac874ca283569bc4f6b1a52b8946 0xd1a6f43469cd86dc8e23b746a868d1a21d738b8a9d15c178def04916341246cd4ade9194d7b594b5a8f22b7568872c9e82468ad579f628127bef049eb3d8fadce8fad6b63db5ac8f2d6292d5a4c4b629300237de04962f4789adf04963363eb457048d62e1cb457 0x86dcde8017abf4285da25f789d5322da41358cd05eaf7c1348ad53566301358bd876de24179def4b15dad5eac8b57ef2794d589b57b36253d794557e6f795d78bc57e77395f7ade57ab6f14d5a89535662d4d5abc46de8921d7248876ce261d34ab0d1a73813abdf 0x57e73793c7a48977226e0c137a4f5ed220c7245870d1ea1b736882dc5612d576c4b565b14b7a584b561b17fbe9c8f5d6714d8b6c8f9d2b61b724a8b0da6d5ecd9b8f1d66d5fcdbe04d1a6a3db5895faf6315eab9c9ff6afa4db68a57eb2797fbdac04d16ad5fabce 0x4f37c13abef6befb355f9ecd8fa91654c7a59004d62a1ca38b4f2ad14368abc86cd1697fce9b9ffa7353c8b45468dc955c8a9b536b1a54e7abd5316a24137bef4f16daa3e748c4f16d193c8b4657a32763e748ba7f2f7a8facde1e26afd5fbcde05eaf3d1b7a34 0x1e2b7d2d3a9b57a36725d869a579f2252d6a394b5a0e52d893c4f5e9a02347de4b228ed2a58364b628ed2d8a3c5356da12c8a3986dc9652c6a3942848d92c7a3b4b16ce43489ab5fefa743459ce870d16a5ea9cd870d2ac013bce4b55dae5da89b0d16fbe1b337a) (l 0x8b69e2e3fa69a09e2b3e5f789c4b571263f78ac15a6b3e1c74584f5f2250a34164289c591a24364b5e5191a27384b5e52e2d734a5362af22ed7ac829cd222d38ac829cd665ed8ac08d2af42358cd08d22b427acdf009eb7c234bcd01eb37e2e75ac8b5ce2d2d3a5b 0x8b0da2e3fc7ad8b4d6b10827164ad5e2a2d389b579ee323fd7be4ad5da12d578b8f1d1a50825465be277801269a575e1b003abdf0d2af7e2d358b8ff6f392c3b7a008eb7c2389bd08e27340138ad4691d620873464ade9152d7b56828851d2b79458288de62da38b 0x939db361c734a09e2738278ace8fde2ba3e789d8f9da68012ace8bb1e356f7acd4b0e96c379bde0d26f783489ce0d22b38247ade08e27792b39568faa2761823454ae255a7ed89d82885223dc58b83288de0c237a8b70de92c3a59828de260c347a4b5f1660ca127 0x8b6d6295e8d698ed115c35bdef4b16d213a48698fdd15e2b746a976e2720b725a4f1a9251b27354b56d212d5b6882dcd612d5b4a00496ae2e389c41c8d1a2e359d4b1e56c027ace08d16b0258aef535e9ac23489a468d5221c238a004b37a7ea9bc4ad65192c3a89 0x9e26ac3489bc8e911622b35894b52da23cb4688f2da2a2cb3588fedeae3fc7ab4b5ed6007abcf4b52e252c4b698acd22a2b37898ff2f792d3a588feeb7a2db389832c48e3fbcde82c84dd2a38454b5f16a0b3128976dab12c7b59004a2ad1a28690d62afe2db789 0x8a94e2402bcde8bad6b42379df4f1e95e2ea58997aa2f52b7a5800496b82347ef81c448d3d4a6c935e2713d8a6c81c848e2c749b5322a6d2c7b498b9d2322c74ab009f3bd4eac9d01ef3bc258bde8bb1eb51a27458adcdaa3f7bce57df9a52c5b6a8b8e2762e38ad 0x4b1ed5a2cb38900af3bd2c47ab97e27363f745808de7798fadbc4ad2a2403abce0d1f3bc3589ac00defbe3eb7cd00df37e2e38ab8fedeba3a97898b8da723ec7bd8b8da762e358c8b0d628346abc8edd1a52b47898b8d63402abde00aafbc012bce08eafbe1b238a 0x4d5f401357c004d5e801279a00496680124670048d9c0123574b115a10c57684b15da12c47689ffa26a3e75cd430d5192c5a360496af92a358908e2af825acde43095198fce9b0d5ef7834569a0d1e26834579a0d15e2402acef0d1e738349cde4b1256d5e89bc) (l 0x4d15ec13457a0495a6812469a04915fc12389a048de6812357f048d5f412357c01e2af4078abc01e27780789cd01e26f40789bc01e26ac03789a00d166803457f00d15f003457b00d15e802789a008e26802379a008d15c01457d00515ec01457a004e26801379a 0x9e2b34278abf09e2af4278abc09e27782789cd09e26f42789af09e26b42789ac09626b82589ac095a6b82569ac095a6ac23789a08d626823569a08d1a6823458a08d15fc23457d05e2b7c178acd05e2af41789de05e26f013569a04d166813457f04d15f413457c 0xd1eb34347abf0d1eaf8347abd0d1eaf03469af0d1a6b43469ac0d1a6ac345bcd0d16bbc345ade0d16b38345abd0d16af03459af0d166b83459ad0d166ac3458de0d163343458bd0d162f03458ae0d162b43458ac0d162ac3457df0d15efc3457bd0d15eb4278ade 0x1e2b3bc78acdf1e2afbc78abcd1e277bc789cef1e2737c789bef1e26f78789bcd1e26bbc789acd1e26af4789abc15a6f34378ade0de2b34378abf0de2af43789de0de27383789cd0de26f43789bc0de26bc3789ad0de26b03569ac0d1f7bc347bde0d1ef34347adf 0x56de1a54a58694f5f1153d7b454f1ed153b89454ede9153b79454e961a52a58694a95da52a48694a91e252a47694a91d652a45894a8e1a52a37894a8d1a5285746468dda51a35694689da51a25694611c991847254285da508471241c4d19071246419144878adef 0x5f6b2257dab895ba26f56d89bc57af5a55ead69579f5a55dbc69576b1a55dab6957631a55d8b6957629a55d7c69575eda55d7b68575e9a55d7a68575e6f15d798c575e62d5d796c575e5ad5d786b572ada15c8b69571eda15c7a68571e62d5c796b571e1a55b7a68 0x869c9a61a7259868d1661a3457868c9a61a2389861cd1617324685c8d160c345782e9e260b778982dcd160b345782c515e0a7345828d15e08734581cc91607314581c8d1607214581c84d607134581c491a0712455ff7a257fbe895fb36257ebd895fab6257dbc89 0x8ea515e2e34578b4d15e2cb7898b29e262c73458b0da6a2ba7898ae95a62b75698adcd162b34578a9d2262a74598a9ce262a73698a9cd662a37898a8d6262a3489874915e1ca789871cd161c3457870915e1b778986cd15e1b2457869d5a61a7389869cd161a7289) (l 0x8f71e263dc4578f6de263db4588f6d15e3da7898f695a63da45b8f691663da4588f6915e3d745c8f5d16e3d745a8f5d15e3cb7898f2d16a3cb4598f2d15e3ca7898f295a63ca45b8f291623c769a8f1d16e3c745a8f1d1623c74578f1115e3ba4588edd5a63b7457 0x9fae26a7ea89c9f722ae7db8ac9f6e26a7da89c9f6a26e5f769a979dab65e76ac979da765e769c979da365db68a9769a725da69b975dab25d76ab975da6a5d768c975da2e5d768a972da6a5ca68b971daae5c768b971da2a3f769a8fa9e263ea45d8f9d1763e745c 0x91a2b8178cde4b0e9192c3a4597dda6d4fcd578f9d3355f7a9b4f6adb12834460d6337a7fe89d9ffa2727fd8ab9ff627a7fd89b9ff22b67fc8ab9fee2b67fb89e9fea27a7fa89d9fea2727ed8ac9fb62ae7ed89c9fb626e7ed89a9fb22767ec89a9fae2b67eb8ac 0x875d6ad2d5a68048d634568acd8b55aac025def4f56da02379ab016337a3e7589531e1ae2b537a00496f95e79cd8b8da693c596b008d66a0872360051668023abe57e75b21a245908e26f92c38458faa3363e759a08de6b82458ae5ba2b342789be57a2b34158cde 0x8df7d2b35688b4da303568cd57af6312c584946ca9211b2a468b5eaf21d245a09737bd2d3c5a63eb2791b28498b69ef10a37464b4e9a20a5126831d6ae0c3257428951a1d37ab8b9d6f62dc5694f571a11a374609a2af61d32ab8b4d1621a2346875c8e13e8d69 0x8b70d6a2c768a8b5cdad3c6b49829c8e22d736a4f1a92d3c684b8f5d5a65f78cd4b4dda80126ad4b0dd612968564b0dda92c35684b4f1a23f76ac872896e2ea5bd86e95a17fac894ada1260a7246005aaf93c6a48471a8a11c3a68470d5a15ecd698f5daf23d768a 0x8adcd262e7acd4b1a8ee1d726a4f1a1261d736a8b5ce6e0c71584f571a93d5c4a4b1ace52c6b494b1a12e3ed6ac53e715c126abd092af363ec5ab4a8d9240135ad048dab63d768b535aaad4d6a571e6f7bd2d6a4b4ad68d12d5c4a831c9622c736897ddaf6072125 0x8d5fc235def4f973362c348a4b5a0ed2d684b4285c952d694c4b5a1312d6b39535aa713b6a484b5ad250a174904d6f3a7feace531a95d081735418d4911b27498b1cdad3d6b494ada8d14c6a9b535aa6e2e85ad004a3be2c78ab4f5a92d3d684b8b1cd2e2ca36b) (l 0x8ee91e61c335704926f27fecde4b1162845cdef00491fe0c7124831cd152c358a4b4f2292c3745831de260c37894ae28e60c71384f6311a1c32478f29eae1dc7ab8f1515d08241200915f13d7cab870dead4d7c584b631192d5c468b1d1aa2c77898b70e2a3d58ab 0xd1ef7e2ba469832848e3facde4b5ed1a3fabde82e848d2c478b9329a2d1b372646cd4911a372357ef5a52b4568871ce2d1b48264688d9e1ba46886e915e0a346882891a14dac890492b3a3ea45c57a31a4238ace420d451083546428dc525ec8bd468dd14137cdf 0x4f1ed596e9dbc4f5f1193dac5b4b6b16c023bce4ad21694d58ab8b5d1ad1a46238f5d1ae0872464ed61a62ca35897a9a761ca28b4b62ce5081534871d62e2e78bd46d68d92b5a364ae28d90a2713861cd1a0a3247468dc913c7aab4f5eaae5ea6cd57df3791b3428 0xa3f2f7a5f768c5b6f26e3ca48a8fa95a43569ad8fb1a6812358c57b35ac345cdf579e5adafcdbe4fab6313d598c4b0e12c1469ad8f69671081745870c8e93dab5c4f5e5713c78564b2256e3eb789095af363ea56d8f695ae3dc56b8b4d6262ba5688fb5e2d283556 0x5be76f23ec5ad0d6af393c5aab4b629181258bc04a2af01259ac04af3bc0237bc871c95c2458ce871c8de1c328a4b4e92d3d5c699ff22b22dc4584f5f1a56c8a9b09163361a32790d5ab357fcebc57aadb65ec69d8fb1274125cef579e5b57fac9e4b5e11a3dc468 0x8284a255e8abc04a2b79afdebc5b62e721b7468048d6ac2358ab04962ac125bcd8f6926e3da69b5b62e6a3ed69a5b5ea721da25804a2b342469ad048da693b79588a951a012368a0d1a2ba7fb8ae979da6d7fdebd05e277d3c7a46006afbd6f9bcd82851612b3546 0x57af1a52d6a4963eae758fad9c82dcda92b5834871d2ae1b728904962b4238abd095a7352c8a49875d22c568abe832d15d2c3a494f56eb035bcde0d1a3793c5b69579eeb61b328a9761a6d2d3a4c4f56da61db25804962fe7fdade5baae761cb23a5b5ea6c017bdf 0xd273bd2c496b868c9252c486b57ab2263d749b4b116257fad9e9fb66f13d794b8768d6e1ba34552dea261a735904d62b52c57894adea252b7a6957a6db54e9d698b6a6f0346acd82cc9621db37a8769e321da38b04e26f41389cd04919f01248bc93a9ef0014aef) (l 0x4f5e5194ecd9b875cd312c34694f229a55f7e9c04922b41247bd57efa723ed45b8b4daf27fd9ce535ed5c3589cd04d16f40147bf57df6793d7b575fef67a7dcabc8f5da724d769c5b2ae695fbdce57df7394d7a8c9f6aaf0135abd53ab6701245bd4a8d2241247ab 0x52de9651945264b562712d586b46520981345de8fad1753b8a4557f7af21b734a04d22ae4d769b049162c178bde04d67781358de4b529b24d789b8f9d2752d496c93562f12d486c8f9d2341245de0d1a6f12c589b4b161ae1d738904d16b65f79be4edea241589ac 0x4f5e9213dac454f569221c737a8f716250845269771a6a1c345883055ee0c124804e2fbc0238bc4f62d14134abc535ed601247bc535f166081235830462a1dc789871de24138ade97ae2b0135bef4f56daa1b75684f56d297fae9c04de77a4d78ac0051f791a4729 0x829cd252d4a6b67f7b361ca35b579e9a53c5b4a04d62b13c7b5a05e33bc1248ac04d62f8179cde8285e263c549b871c920147abc8770e254d7a58535e9661ca345116b7bd4dab898adda68127bcf4f629155eacbd4f5e9153d7a58872cd201348bc4f5691a1ca358 0x4e27794c7b594f1eda27fcabe57efa763ec45b8fad1701345ce9feeb395fbc9d576b1a0023bcd8fb11755facbd468d0a55fcebd86cd2294d7c698f1da2a5ec89d972a26d1a382557efb354e59bd57dea7a3ca49b04d6af01245ce82dc8e19dacbc9b9ef354c7a8b 0x470de261ca4894f1ee250a452641c4d164cb68a0d2f37e5eb89d0d166f859bcde4f6ade10713250d19eb81389bc86cd160348bde4b5626e5ea69b872ce254c7a58531e56e1a34798f2516d3c89454f6256d3d89ac048e2b93c798b8f25e2d1b382686e88e28fabcd 0x53562722753454b4e2ad5e8dac01e6f355c899b579f5ad2d37ab8f5d66c079cef8f5e2722c737a04af3782347ab4b624ec569cde4b128e52d7a3c8b5e26e2c789b535a2710b17254b160e61b724697def3817bcef048ef3a3cb78a470ed152d596b97b26f55d799b 0x4963d2d5c8a4b631a401258c8b0d1612d5c694f129ad3c8a6b4288da52d7a4b4ade8d22ed58c01626f10a372600d2af63c789a57df6b00589cd0922af65ed6bc00492f54cab6808d62b61d23898bb55b0279def8b28d2d3c48698b60d680128df531a66e2d749b) (l 0x8b4da680259ad09626b62ba3458b68d6c02abcd08d16312c4a698fe9e252d7a8b8b4dead8facbe63eb6fa7fd8bc4b5e56d2d7a5b4b5e9653d7b8c5ba26f22ea7898b695ad6e8dbc4b0e9623fdace004a2b4258adf535ea6e2c75894a515619eadcd0962b3e5f869a 0x8f69e712937588fe96263fa7cd8fe915e3d74894b51e243479cd4b52a264da8bc8b4d22a2c389a5fb362e2d359c8ff5eae2d368b868d624023def8fb5624356abd8acd1a0379cef4b5e5622da379976a6f03468cd53566f22ea78c86896263da48c8ff5eba2d349a 0x4a2b93d694b4f565180789ac00d1628278bce8b28d6c2389ce4b1ea2d2c7a5b4b1e964079bde0d22bbc0138ae04e2bbe5d86bc8688d640789ad4b6b1596f7cde4f5f12e0ca1388f711ea2dc3894f6b1ea0a32498b0d66a3fcade830cde92d7c56091e7352d3789 0x82dc4992d5b464b56da92a684982ccd5d2d5b6915a6bbc01589a8fa9eb63ed7ad4f625ad2c59464ad64d12c7a4b81c44951c253847095a53d8c694f529a42359de8b68d313d496c8b9d2762d7489004da693d4a6b536b1ad4d596b468d1a54dac9b005162a0a2458 0x4b5ed650723124b1ee293d7b8a8adda290413128add15c569abf8fedeb12d578a8b6d5a63db46c575e1a52d4b59931626d1b2769829c5a23f75bc86dd1a52d3b699ff6f792b37485362da52d3b9c4b4ed6425bdef636aef12d8b468b9d2722e78ac4b4eda11a2846 0x8fdd2ad2c4b7a82cc9ea3cb48a8b2da692d4abc00492ac358abc15a6f3dafbcde82c851e3a84698289e24258abf86cda2a3ba68a4b4dd692d3b5a46915a60cb124a3aeaf12d7c8a4f5f22a7fb8be6bb36f12d4b8a8f6e2703458bf535ea252d8a594b5ee254d7b8a 0x8708ead2c386a9b9e2b52dab5604d1628347bcf535ee313d594745c8c94237bcf096af3c235abf8f6d6327fb89a8fed6ae9fbcde8fea26c03abcf4b52d60258def0de37bd2d7b488b6deb20cb1254b5e9613dbc584f5eda23fb4574a8d1212a574853562260cb13a 0x4f521b22e748b57df1a55e7cab86dd22a4c769a63eaf362ec5ad97b1ab401258908d2af207213609e2f78025abc46c9ce22ec5ab97aa2b62e735a82dd1693d68498689e240258ab4609cd92c3b6a9761a713dbc464b16d2a2e37cd004af34012bef0048ef8012abc) (l 0x575eeb18fbe9d8bad6b22cb35a005ef390a376908e7378789bce8b696327eaabd8f9daf55c7a6a97a9af61a24698f9d66e1b278953569a23ea58c4b0ea6d2c389b939daf62e78ad4b22d192c5b4682dc4924f7bcd00d2268025ade939ef354d8a9c8b1cd222e748d 0x41894492b376a8b0daad8facbd8b0d624038ade00d22ae08312646d1da63b77898ffaaf22d358c8f9deb62ca58b4ade4d57eab9d08def397eab895fef6262eb78d52de9a13d7a579fee3352c7a48009efbd4e7c8d535edb22cb58a8badf365eb6ad8b5cef27db8bc 0xa7faf363ea4790d1e7bd5e798d4b0e5623ea5cd4b0d6267fa9bc091e778347bce4b1295c3589ce004d6f25cb89b8fb16343568ab4b12da23fe7bc8ff9eae2e389b8ffaf363eb7ab8f6de310624120916af11a45680de277e2c34688b8da6e2e37bd00d16ae2e35ac 0x8b6cd323fa7ad4f5ee252d687b96e1a692a3759004922e2eb38a63efab61b24589f6eaf023458b976da692c4a894a114d97fdecd00491f52c79464f1e5603569bd08d22b01589bd8fb162e3c7589579e9ac3589bd8ea56252c3a688fddb363ed58b579e6f402589a 0x86c9168012bcf56e29a027bcef4f629192e7c374a8d1655d896a006f3bd2c4a5857631aa2c737b571e1a8346cde8b5d66e5e869d8f212ae3d74698f9d1612c48ab0d2337a3f78ce57a2a760b345a0d1efbd2c37ab821c5152c38ab8fde2f95e8b9d8b691621b2389 0x57a32f62ca56b8ba8de56e79bd005226a3ea9bc8ba95b22ea56956e259c014abc5fab22e2ba3794b2ad595e8bcd0d226fa1a74589faab355d89678bacde808bcdf004a2b20b87898f1d1662b778a 0 0))
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x468a125823565bcd469d23584bcd89bd458a5acd258a3abd0137234912467bde237b89bc27ab69bd5abd246923ab9cde4589abde145834688acd8abc23467ade1256012369bc123401349bcdcdefacde589d7abc9acd37ad1237469c8abd235a9abc37ac12577acd9adebcde589c7bcd589b469b9abd37ab24587abd237aabcd 0x2348124817acbcdf7abf23ac78bd7ace58bd268aabef12477cef458c3bcd35ac57bdacef35ab459c5abc689c012446ab245a346a38ac7cde7bef69cd68bd9bde12352379137a68cdbdef237c9ace3469127a6bcd258927ac68bc68ab458b27ad58ac257a234b2378bcef459b89cd8ade1245358a78bc246817ab58ab58ad8bcd 0x7adf137b49cd356b38ad78cd58bc125a7def013a8bde7abe58cd569d269a89ac37ce269b0234248949ac012737de37bd9adf68ac45ac789b2357257b235937ae1346267a8ace79cd589e3abc37bc037a46bc49ab23ad234c1358348a235b58de03469bdf79bd68ad48abadef237e49bc57ab59bc569c3acd238a123a248a178c 0x349b369b49bd9cdf27cd57ad2369023579ab578a569b469a457c456b357b1345357a579b9acfacdf46ac4689789c2345145a037b459d13781278458d568b247a6bcf9abe135a28ab7cdf345c2459679b024646bd36ab45ab237d468b07ac246757ac8bce9cef58be78ad345a2689245789ab2456689b378a07ab37af589f47ab 0x14659cd249b679c689f69deabce3bce258b358b269d57cd346b0347235c358c489a356839ab35bc48ac23ae8bcf12362cde27de568d457e79bc8abe9bcf89ad69ac689d457b4568379a35783458278a2478178a457a67adabdf37cd9bce128a347c489d457d234a6abc13ab259b46cd45bc379c278b35ad236a245b7aef34ab 0x134904573569078c57de257c36ac28ac18ac0126127d257d48bc3cde126a246a25ac56ab2368479c57ae678c89ae79ae79ad79ac78ae78ac78ab789d69ab579d578d578c578b3789367a347b347a25782569256823471347579c368c1456468c236737be0458247d347e678b167a89ce078946ad6acd567b59ac269c59de5ade 0x78a045603579abf2bce15783cef37ef7bcf47ac47bd123b7bce3689247b078b378b169b0136459a68be4acd4abd1468023737df347d45bd2789489c259a3478678d379b246d017a79deabcf78af13ac17bc348959ce3bde178b489b7bdf8abf7acf17ad67ac256b9aef369a29ab38ab01458bdf5bde07bc137c35cd38cd48ad 0x148a248b015a138a034a2abc0245479d037c38bd5bce457f278c135c138c035c2389378c238c5cde246b49ad035a346c8cef17cd256a6abd6ade016a8cdf023669be12ad23cd25ad12ac069c57be89af79af689e678a59ab589a579e568a567a456c456a4569357f357e357d357c345b34593456267817891689167814781357) (l 0x27b24ac1238478a37cf249d257901253aef1348148938ae567c145b68de39af3acf34ac25673adf013539bd124a169c359b239a14698def3589034859ad0148389c89de29ad5ace567e45ad48bd259c5abe137d26ab59bd6cde146a258c0459025825ab39ad359a356c1abd046b125b57bc356a126823bd23bc29bd29bc6bde 0x145756bc6bce157a027a79be369c389a037867bd679d127b9def39ac025727bd45ae347f127c48cd367e3abf238b035b03ab37bf5abf35bf 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x3457, 0x5679, 0x5689, 0x569a, 0x679a, 0x689a, 0x789a, 0x3567, 0x4567]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
  bindOpt (addLit s (tri 5 6 9) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0xa7 0xdf 0xa5 0x47 0xf00fb0f 0x1170dba27 0x46088884e09a3d34ab5c76a23 0x213348b5407827) (l 0x22223d24c7b9c79a1 0x1c5857196a7c29008 0x11111caa64340f451173 0x230272684b4d1a975 0x230213446b5dc6981 0x3c1a008 0x7b8d5828f08f027 0x38f42683d6c927) (l 0x1a424422987808 0x1111c7a13 0x1c7ad51fa694048a3 0x44471e0ec0495f07a6811d922 0x1111c782724c02491853 0x71e8481d8bd01201d679934786dd60122 0x1c782701ed756c88f 0xe3d092d74e40996c922) (l 0x2701d 0x1b822 0x8e09d 0x12013 0x28013 0x2801f 0x1c824 0x40856) (l 0x49868 0x65892 0x6b09f 0x8f09f 0x10015 0x13015 0x13021 0x29015) (l 0x2c053 0x29021 0x30053 0x1d826 0x21826 0x2183a 0x2c027 0x30027) (l 0x41858 0x45043 0x4a08b 0x66043 0x660c3 0x45860 0x5088a 0x4a86a) (l 0x66894 0x738cc 0x9f0cd 0x900a1 0x97121 0x2283c 0x46884 0x47884))
(n (l 0x4788c 0x628bc 0x8790c 0xb395e 0x91904 0x92922 0xbe95e 0x5188c) (l 0x9190c 0x93922 0xc097c 0xf79ea 0x139a6e 0x187b0a 0x1e2bc0 0x94922) (l 0x6d0a3 0x740a3 0x910a3 0x98123 0xa0123 0x4c08f 0x680c7 0x8c10f) (l 0xba173 0xf11e1 0x9390e 0x93924 0xc0968 0xc097e 0xf79ec 0x68898) (l 0x75898 0x758d0 0xa10d1 0xa1119 0x94926 0x9b934 0xcf974 0xd0974) (l 0xd099e 0x107a0c 0x149a66 0x9a127 0xc7181 0xc918f 0xfe1ef 0x1001fd) (l 0x140273 0x142281 0xd119f 0x10820d 0x14a291 0x19832d 0x9a0ed 0xd899e) (l 0x9b129 0xd0191 0xd2191 0xd21a1 0x1071ff 0x1091ff 0x10920f 0x149283))
(n (l 0x14b283 0x14b293 0x19932f 0xd99a0 0xdc9a0 0x113a0e 0xd1992 0xd2992) (l 0x108a00 0x109a00 0x109a10 0x14aa84 0x14ba84 0xda992 0xdb9b4 0x111a00) (l 0x112a22 0x154aa6 0x1a2b42 0xdc9b4 0x111a10 0x113a22 0x153a94 0x155aa6) (l 0x1a3b42 0x1febf8 0xdb9a4 0xdc9b6 0x112a12 0x113a24 0x154a96 0x155aa8) (l 0x1a3b44 0x1febfa 0x1200a 0x1300c 0xba022 0xf1022 0x133022 0x1300e) (l 0x2c00e 0xba024 0xf1024 0xc9056 0x100056 0xba026 0xf1026 0xc9058) (l 0x100058 0x142058 0xd1060 0x108060 0x14a060 0x11a174 0x15c174 0x1671e2) (l 0x2101e2 0x1c1266 0xc04821 0xc04835 0xc1380f 0xec07803 0xc0d8c3 0xc268d9))
(n (l 0x9805 0x49c0281f 0x7bc0281f 0x9cc0281f 0x144028db 0x3a43d805 0x49c1280b 0x6041280b) (l 0x9cc1280b 0xc3c1280b 0x4f849 0xa807 0x1c298db 0x1c7487d 0x5084b 0x93811) (l 0xc0811 0xf7811 0x187811 0x1e2811 0x63811 0x5184f 0xdc89d 0x8ecd289d) (l 0x6944eabf 0xb550989d 0xe254b89d 0x8f4db89d 0xb04db89d 0xa809 0x49c04821 0x24c0821) (l 0x7bc04821 0x9cc04821 0x2587821 0x2410bc5 0x2462821 0x24298db 0x247487d 0x9c9380f) (l 0x9c07981 0x7bc07827 0x9cc07827 0x9d8780f 0x9c07bc5 0x9c078c7 0x3c6883b 0x2181b) (l 0x6c458ed 0x5084d 0x93813 0xc0813 0xf7813 0x139813 0x187813 0x1e2813) (l 0x63813 0x2281f 0x3b40f88d 0x51851 0x27d1d9a5 0xb550989f 0xe254b89f 0x27d609b7))
(n (l 0xb5d1289f 0xe2d5489f 0x11055489f 0x93815 0xc0815 0xf7815 0x139815 0x187815) (l 0x1e2815 0x549a88f 0x63815 0x546883d 0x22821 0x3b41088d 0x51853 0xdc843) (l 0x113843 0x1a3843 0x89c7688b 0x3b5a388b 0x1138a1 0x1558a1 0x1fe8a1 0x69450a3b) (l 0x69450abf 0xb55098a1 0xe254b8a1 0x8f4db8a1 0xb04db8a1 0x104c509b7 0xb5d128a1 0xe2d548a1) (l 0xda927 0x111927 0x153927 0x1a1927 0x1fc927 0x11b981 0x15d981 0x1ab981) (l 0x206981 0x1689ef 0x1b69ef 0x2119ef 0x1c2a73 0x21da73 0x22ab0f 0x7688f) (l 0x23c9a9b7 0x89447935 0x23c9aaa9 0x23c9ab45 0x23d1c98f 0x23d5e98f 0xb4cfe88f 0xe1d4088f) (l 0xdc8c7 0x1138c7 0x1558c7 0x1a38c7 0x1fe8c7 0x43d1e9b1 0x43d609b1 0x43dae9b1))
(n (l 0xb5d0f90f 0xdcd0f90f 0xe2c87aa3 0x43d9fc5b 0xb6519969 0xe355b969 0x3441e9b9 0x89c1e8d1) (l 0xaac6883d 0x3441ebfd 0x8f4da925 0xb04da925 0xd74da925 0x104cda925 0xb5d11925 0xe2d53925) (l 0x110553925 0xb651b97f 0xe355d97f 0xe3d689ed 0xe1630a71 0x113845 0xdc8a3 0x1138a3) (l 0x1558a3 0x1a38a3 0x1fe8a3 0x8ecd28a3 0x6955f8a3 0x695ad8a3 0x84d6a8a3 0x84db88a3) (l 0xe254b8a3 0x6dc51ac1 0xd74db8a3 0x6de098a3 0xb5d128a3 0xe2d548a3 0xb651d9a1 0x11e9b9) (l 0x1609b9 0x16ba27 0x1c5aab 0x22db47 0xb64d2a3b 0xe34d2abf 0x6962eb5b 0xe3d09ad5) (l 0x11156aa13 0x117db8a13 0x1185c4a97 0xb651e9b7 0xe35609b7 0xd74dbc5d 0xe3d6ba25 0xb5e22a25) (l 0x117d12b73 0x118554b8b 0x80881a 0xc17822 0x81184c 0x81b84c 0xdc28004 0xc3b854))
(n (l 0x47864848 0x9429008 0x6c45856 0x25417856 0x20658fc 0x68850cb 0x480260cb 0x786590c) (l 0x48865850 0x14851043 0x2641d860 0x5066904 0x806690c 0x48866852 0x488290e7 0x3343e130) (l 0x986690e 0x98870e7 0x49061858 0x33492058 0x49073858 0x33441132 0x49866860 0x3349a08a) (l 0x33c9a08c 0x368d1169 0x488da169 0x69074169 0x8d8be1d7 0x5f12daba 0x96d681ea 0x34447134) (l 0xd0992 0x498c89b4 0x498d09b4 0x6d89a1a1 0x107a00 0x5d51aa00 0x5d51aa10 0x8411c98f) (l 0x499111ff 0x83c93222 0x8d8c01ff 0x83cc0236 0x83d12134 0x83d1c18e 0x8f0d81ff 0x83d1e1b0) (l 0x5d55ca84 0x5d55ca94 0x78d67a94 0xaf4c7a94 0xb4cfea94 0xb6519a94 0x49941aa6 0x49949aa6) (l 0x60141aba 0x60149aba 0xa4cf72d0 0x4d149aa8 0xa4cc72bc 0xa4d691fc 0xb00d8293 0xa4d6b21e))
(n (l 0xa4d6c232 0x9c997b84 0xcbdc52a2 0xcbdc62b6 0xb654b235 0xe355cb32 0x84d1e1b4 0x6d14bac0) (l 0xa5d6b222 0xa5d6c236 0xccdc52a6 0xccdc62ba 0xccdc72d0 0xfa5ab45c 0x1181f4b84 0x8424007) (l 0x9c06848 0xec06848 0x8848 0x7c0284a 0x940584a 0x884a 0x1381280b 0x9c2700d) (l 0x23c4e011 0x49c118f8 0x43c8e011 0x8cc094c 0x8cc0952 0x44bb169 0x6944e976 0x6944e9a6) (l 0x7bc119c0 0x984c 0x9c07850 0x3c1d850 0x23c0989e 0x1ec748f6 0x94938f6 0x6c7d0c3) (l 0xbc668fa 0x94938fa 0x31c128fa 0x6c6191e 0x478178cd 0x1dc8f0e7 0x43c8f013 0x33c1991e) (l 0x3a43d91e 0x2091e 0x94c0950 0x94c0954 0x6944f978 0x7bc129be 0x7bc129c2 0x798099d7) (l 0x84d0b09f 0x9cc12a42 0x2800a88f 0x9c938fc 0x9c7e0c7 0xec7e0d1 0x3f0418eb 0x218fc)))
open T8 in private def ml1 : T8 := (n
(n (l 0x3b47e08b 0x508fc 0x549010f 0x480108c5 0xd4900cf 0x4803e8e9 0x9c900c7 0x3441d920) (l 0x480418eb 0x21920 0x3b49008b 0x9cc0956 0x54bd169 0x6842197a 0x6a8d0843 0x694509aa) (l 0x7bc139c4 0x89c669c4 0x54f41d7 0x84c50a18 0x84c50a2c 0x9d39a48 0x9d87ae4 0x93904) (l 0x93922 0x48847935 0x63922 0x3441e922 0x488428eb 0x22922 0x4887688d 0x93940) (l 0xc097c 0x23cbe18f 0x43cbe1b1 0x684be045 0xc09ac 0x23cd618f 0x31cd619f 0x6b0d0845) (l 0x694d60a3 0xf79cc 0xf79ea 0x7a8fe88f 0x87cf510f 0x8ccf5169 0x89c679ea 0xf7a1a) (l 0x868fe88f 0x869068c7 0x8cd0d169 0x83d0d045 0x84d0d0a3 0xf7a2e 0x83463a2e 0x8b90f90f) (l 0x84c51a2e 0x139a6e 0x9b95190f 0x9b95b969 0x9b9669d7 0x139a9e 0xa794088f 0xa79488c7))
(n (l 0xadd4f169 0xa7949845 0xa794b8a3 0x139ab2 0xac847a81 0xa5c51ab2 0x139ac8 0xa5c51ac8) (l 0x187b0a 0x75d85369 0xe058525b 0xe059d25b 0xccc51b3a 0x33dfebc0 0x600db937 0xdc980) (l 0x894f7137 0x7b91c991 0x1139ee 0x7b91d9a1 0x7b91e9b3 0x8791c991 0x113a32 0x9c954937) (l 0x9c95e991 0x9c9699ff 0x155a72 0x9c95f9a1 0x9c96aa0f 0x9c9609b3 0xb5d39221 0xa895f9a1) (l 0xb555120f 0xad954937 0xe1d87283 0x1a3b0e 0x83d87371 0xe2587293 0x885b9b0e 0xe2d872a5) (l 0x1febc4 0x888d2a3b 0x113a36 0xa98d2abf 0x84d532d5 0x155aba 0x84d5d2d5 0xb5d12aba) (l 0x155ad0 0x6955fad0 0xb41609b7 0x695a135b 0x84da1371 0xe254bb42 0x1a3b56 0xe254bb56) (l 0xdcd12b56 0xe2d54b56 0x1a3b6c 0xe254bb6c 0xdb1ae9b7 0xe2db62a9 0x1a3b84 0x695c235b))
(n (l 0x84dc2371 0xd75c21b7 0x895b9b84 0x695fc411 0x84dfc427 0x10fdfc297 0xccdfc459 0xcce06459) (l 0x110554c0c 0x6de09c22 0xaa611441 0x69608c3a 0xcce1d459 0x6de09c3a 0x69608c54 0x84e2a427) (l 0x11521fa97 0x115220aa9 0x84806809036e3491a22116215ae9a524c3262e343 0x1111c7802 0x22238f6ba3184e0140a64806198e3c64d96c9a5 0x1c789971200dae8ec11e22c12a0059e0ed6c937 0x1c78995ae00c5034346a14c05123 0x264018ed3f84dc0a122) (l 0x29626620c0a920 0x38f424b4c01b5d1da09da18a23003356c9a5 0x22238f 0x1110689ee4e44391e9a1 0x88d979b54708f5b9b84 0x204f185bea73 0xfa5ae45c 0x66c6165e02541ad7262505c2ad94786ad119b80428dc1b807) (l 0x336309b14e4b6560898 0xcd5822616ca3a5aedd51310d24c602309b1 0xcd5822608ca3c 0x8bc615266d56c23d01268541821 0x12c615267a563b8f 0x4c1158c26c0852d971803954272 0x6122b1854990a036681c5803 0x131184d810b34200d5401b) (l 0x6c00a19d43e7a022008 0x6666856c38e 0x4c461216e3c0db8a 0x52f1854990b71e06dc5a1f 0x4c4612160087bb8f 0x36042cd08021eeb656ba1f 0xb044c1193423dd6c843 0x118485a3a43c06d1eb8a36a88c24b2f) (l 0x98233184859a15b28780da3d19a83db838a 0x2623038d2387b82204d0288e8408033d0084461b052711511ad8 0x131180299cb0122281038e 0x988c0e34931b50927b829a3a39606c048bb1147a8d8020 0x988c06849311e0927b8299cb0360245d88a3d42f4181b0 0x11526a680763878aae3d5aa0f5ae4808e0440a61340a003 0xb044c119 0x4c1188c200c04b8f12a45c8a853) (l 0x8e1a069599a0124d1854980301c06d552d147a9b80e88d 0x1608988c200dc6020 0xb044c46136a8f4d0921 0x1608988c20845e9b261c684a19b7 0x2c1131184108bd4e488d5fb8f 0xb044c4610060840a272572e14d007d462b5d69920 0xd2b8c6e06851b99c 0x1608988c200dc6014))
(n (l 0x58226230b8c02a2f4da9a1 0x1608988c200dc60bd 0x2c113118401b8c 0x58226230b8d 0xb044c46136a684ce8bd26ee2899b8547a20c8a90b 0x667184da9a14468f56891f 0x4c461718008da81b342674a180970a478912a24e4228d823d2e4adc100bb 0x4c46100406dc790b) (l 0x988c20080d94326823568b8f 0xb044c46136a684ce8bd 0x1185498cf012e2c8f021 0x988c2a9c0101b57ed6d1ead8447155390ec5a833c04935 0x4c46154e0080db5b47a7b9392d346202446935 0x5831840101b144279c2ad74620809a1b754650c0380e 0x131185538023408f45ea0e46202410935 0xb044c461) (l 0x988c000d11844042b5cf738f5b08d4d819d474e340917a3d00614984d 0x1d83d36400c04053088b5d68b8f2404722aa0f26a4dcd00ec70ead51881a 0xb044c003 0x5822616b01b2686c091009 0x340d29267168f426921 0x5822608e9a1 0x160898 0x47a674a19fd44a2f4f71f8) (l 0x582685c7ad68c288d4b8d052603804122 0xb04d0b8f5ad18511a971a0a4c4e00e 0x23d3dc23899026 0x160b8f5ad184da9ef07a03473224 0x1c7c611a27a149815 0x2d63dc0f08710c04c0400f137 0x2c13423440483b 0x124710b409ab8a380098451ee) (l 0x1c42d026a0e9c504e3887009000e 0x582e3d6b46136ae216813507ae28272ca38003c13003 0x582e3d6b46124c6d5c40d15a04d41d03d 0x4909a84209c03c7d08b 0x1609a171eb5a3092671034568009 0xb04d0b8f47b184dab881a2b4004122 0x2c1342e3d6b461 0x2c134b180da9ef) (l 0x1609a171a47068811 0xb04d0b8f5ac48949809 0x2c12eae3d6b0443dc675c692026aa5d0fad10107a8018d0 0xb04d092271a020870d1 0x1609a171eb5891388 0x685c7abf 0x9934a889fc2961a0e0c7e9ac08917db7020 0x342b6091b8d24eb414909570e3440483a1daa062f9ac) (l 0xd0ad824649e1fa9212a345660090743b62f1ac 0x34248c9a80907423d481ac 0x582685c7ad6 0x38f144b45c69b62382398708547287007803 0x1120446dae348e11e26b1562f8d012a8e40780d2e64c48687c0400bc2898c2df10d49827 0x2640491e3606745a2390047a84500e 0xb5c049ac04c8ccc8895 0x1609a171e024d6122) (l 0x1609a171e024d62d88b710d5d80e 0x264d0b8f5ae050d621c43c49d6c45557803c470fc 0x264d0b8f35887892810024b615e17e01e6350d003 0x6856b80935848d6c0261da64468895 0x99342e3d6b80935848d6c4555785f80788e 0x2c1342e3c049ac5b110d5d00e 0x685c792787c7b8472bd 0x264d0b8f5ae0245112324e01d1ea378b71095d80e))
(n (l 0x342e3d6b9ac43887893ad811caf007a1b 0x38f368ff16cc61 0xd0c450126b091a0e8c06a9490ec 0x2c171eb5cd6c61 0x7c1ae04403cc8803 0x1ad5b08f430236 0x16080871a4889023c 0x326e3cda3f8474641c4c61) (l 0xb04d0b8f 0x264d08d08c26d5c62395b2b5cd613601202846803 0x99342342309b57188e56cad13580241a18e072234010fc 0xd09b55b208446a3d 0xb04d08d08c2a4cdaa3957a8e8d603d 0x5826846846136a8e56c83c 0x26468461140e1412a6d 0x2c10286b40d002) (l 0x1609a11a1184daa3957a8e8d681a 0x99343184daa39474b656b9ee07a6b40da3d 0x40240d098 0x1e80944caa87e899146b6100b8e 0x2707a024219652ce1144c8a3320afc502d8 0x103b028068478533260d9009e34ced695f38e 0x25fe0450a6e3d0d461 0x45741e8092beaa9fe0fd11a59c228535b0afdc7a1a) (l 0x25550fd2ce115a10da54cb65b8a3b 0x24228535b2e3d49213 0x40380a01a 0x91fa28dc7c61 0x22ba024210fd71d1851aa3112a14d08845 0x201c0507eb8e8c28d518a01370264299a4 0x13185130d0042b491288d 0x8c2b5a14222) (l 0x2d871f184d2ad7 0xb6230a2644a8e8dbb89 0x16c4615a034160388 0x9c1d83d01257c26ad81fa289c78448c02650d123 0x9348e2410a97 0x38f26cdcd1189f 0x1d95d01257c0dad871f1804c853434340d2b8c 0x2d84746dd12b73) (l 0x88a264f3b8b2ea0dc9a2b9 0x13116300996e479ce2b8b2444d8680344ce5d4761a4 0x1c78993ce340d2abf 0xdad88c042d60388 0xb60db89f 0x92bee3e300996e479dc3b8b1a0894109a0 0x201c0516c0fd 0x100e09a3f1c74614628ec4c845) (l 0x115d1404986838e8c28d518a3b1324d8220a3 0x272ba0240d8d08c28c5ba0990a65d4d008f44a435c52d7 0x100e0283f1c738c8c28d518b74476b04101a0 0x201c0516c38e 0x15fa2541e89a2f443 0xb60db8a3 0x40380a2d8 0x1d95d0122816c8fd370aa9fe1fe8c2b54d00a3) (l 0x1d83d01206d6c8fd2466e1553fc71d184689a00a68481008d582e2d18388 0x7a0256c8fd554e3968c61340369533427f0dc410294 0x48fd36d184d28a3 0x7a0247e899247184681a10a68e046b88 0x76024502d91fa6d9a32d350aa79c38a3 0x7672c049cd036b647e89926aaaa302cb59ea99c3b711b4d0960b89 0x4607103411a1a0 0x4ad91fae3cd28a3))
(n (l 0x3b07a0240dad91fa264919b871e694c9c601a2a48101a0 0x760f40481b5b23f44c9352466e1c79a53271814f0d1 0x91fb184d28a3 0x16ca3b6b65c8baa1e268e2a202aa 0x461526b00bc980 0x1e8d024478c762aa575101b9b8c 0x2309263c6e2d5d2cf 0x48bd09ab647e89726ce3a308d03426d410b8a) (l 0x48d0042a45c588d 0x1d80913318091b8a 0x26d180daaab 0x38f46cd7068180 0x5b2e3c681a0 0x760245eb8f24464d6023c36ea08102cf 0x38f3426dd6a9b8 0x1c7c60244340d09b74ce3b1672d5) (l 0x40380a0fd 0xb646817544c8edad972268e28fe213 0xdad91a04d8f19751d8b5d1db5b2e48f49a38a 0x1936ea6396aa0f 0x1b83266ddaca73 0x48fc2400856b88d 0x930d08c2ff160b8d 0x956c8d026ce3cdac61) (l 0xbb036239601938c2a4d6ba25 0x17606d6c898716e3d07936 0x807014 0x1d9264e455e308d109a888472d30366d15438a 0x6023092109a2396a9b5 0x49a3092109a888472d547a6816ca13 0xac6171e48426ad8 0x202a265070d0) (l 0xab8f242135c4ad9 0x807099 0x807461 0x100e 0x2d92504995caa6 0x11856cb2f41e1dd60a3d24f16cc788f 0x2d93426d447a3d 0xccd6038c) (l 0x78998c20f56c9a1526cbd0782f0eeb5cda88f 0x8c22156bb8d36e4d4412bb 0x280251aa31090111090ec 0x7814012e384cc615b00ec1b922 0x104c 0x4615b206c42aaa246b5cd020e5aab051e87c04c23c932a7 0x8c2b64429230a41f006aa671636d5e851 0x78098c20e81e9235aab4c1388f) (l 0x230ad9036215fe123320034762a67165a4458c71d21f0291a4 0x140025c74615b20e80d83d10aff1132aa2466d0d020e44409803926 0x2308852466d553a9701ae3509051 0x80d8854785f5ba9a104c8396aad3718b042844209c6008aa13 0x1f1840d9b535ae201338d574848280ec 0x80a38e1331856c83d 0x4c610a28f50705354e84dbaa6f 0x1f18413a3457ea9db888f) (l 0x368aa9c6b8a 0x406cd092712a238c00fa 0x230ad37f07f560b8d 0x80a38e1331856c9b4 0x3c0a0098c250cda8273408395388e26a84d1d0850a65f024ac1 0x3e30ad91a209d6b9a141e88c82849 0x8c25f5602bb 0x96c8d136a09876a23244e121d1ee03cb5cd0a3d))
(n (l 0x10998c2b64da8264263b44623a4789cc02ac1 0x8c00ab0017b8c 0x26309a00a6695aca6f 0x402630a351a209cd02d72e688c299ea1d8214c6049 0x7a3504eb5cba88f 0x10148c28d5ba027320b5c91173266414d2005 0x405230a3504e640d02d72e601d11933360414d208c00807c09ad4 0x71c09876227) (l 0x23b246b5c021a5 0x138e8c28d5ba1430360989188e00ab5c428bd3206814a9a4 0x2028e384cc61 0x7814012266302d9596b3c13a0e2448ed090d0 0x8c0b64cfa3b 0x4826244aecd88cd 0x8c0098762ab 0x2d5246e2c02213) (l 0x11816c8262463b4d2b8a 0x4051c7099 0x80a38e 0xf028e3e30b72244b49098ec04ee211d88f 0xf04eb60d088f 0x71eb591d2c1 0x1c7c617144881308f036e2002ad9 0x71ee295f2c1) (l 0x138f8c2e29098ed04c049601ee 0x4781b426b482822e 0xf71f185c51231d80980d805 0x1c7c6171448c769ee 0x20291844cb8a 0x7b8f8c248842bc40926949aad7 0x1ee3e308857884d4c9ad657c7a88f2c1 0xf71f1855408504ea88029935ac88d5f2d1) (l 0x38f44cdc95e2bf 0x271f185c59221da098092bf 0x10148c248876826024695681ee 0x3dc7c6124609c762d7 0x8c248c132d642601463851 0x1c7c6168c63d6b9a4 0x71f184132d5 0x1310f41adc9c4a2e) (l 0xe3e30b8b24609876a23 0x80a461 0x4050139221328788703a26ab516ca93 0xa5c9ab892f8c28d888d 0xf028e3c911a5132b58db0d0 0x1e09d11a977127f42490f 0x1e05004c6004e214d2a23286e25b69352e66d8fea3b3d408424a25 0x3dc782710a2600fad7) (l 0x4050138ec 0x3dc78275ae264d020f 0x88b18107388 0x11a012a2103d0cc 0x80a38b244b450eaa326601e2a9a05726909891e 0x30e788899b819057e87cc7b8d 0x80a027 0x12e3e3002600e488762d7) (l 0x1c799311e83d1bad9 0x40249136d27ea48029eb 0xe3c1301b244e2d6b225712db5ab8055806dcf510f 0x19f1dab591da1e 0xed71275db9297 0x1c79221dab594b9eb5500bc3b9ee 0xa5d1e2d8 0x71e09876a1361c0f00fad9))
(n (l 0x1c78261dab59601af0ee6b54ba93426c381690c26e0f0689ea 0x222aab 0x71e099c59221dab596010e05ea5d87895 0x80a122 0x38f8c006c7608f5ae888d0388 0x12311eb594b9a0114af5c4abe 0x35c592334001035aa7 0x38f036b506385745e5f4d6ad9) (l 0x80a0ec 0xe3c76a132fa8bc12ad9 0x71e0996ca3b 0x1c78ed5ae4996aa0d 0xe3c131231dab5cd2926 0x87ea55b945e 0xe3d112d6578dc22f2c1 0x1014) (l 0x103c2e718507a092d0addbac5f 0x549aa3b6e24d91738a 0x10ed8c28ec4b9fe6e288953b8a 0x138e5823b56cc61 0x4b5c1e22f12e83873920 0x4e381e0ed45e8ee30ad5 0x271cb00da8ec 0x4e3c762c1) (l 0x271ea5d6a2c036b184c7920 0x1571ed68d8ad5 0x2 0x2d50a684cd2009 0x1184220ec240b640a04d424dcc13a3b7145c8f0223 0x1132d53004d1baa0f 0x583184912d95aa6d44e23a07834404934 0xc61d8280261a4) (l 0x488760145aa1301c135 0x2c18c24887601441ee2105a3a2864d11e0d0 0x160c6170a148079ab 0x2c18c2488762d902883dc420b4741307b134 0x9101434069429a73 0x71c3b100ad444aa9d549726b623cbab84 0x71c894d003c11e02467853 0x160c61244e3876120) (l 0x71c6816cad4 0x1220288d518a22 0x990880556b9a046a8c49a04c 0x9338e1d84840a84d 0x2c18c2489c70ec 0x1223400f004a73 0xb06308ed3426d56c83d1a04d807a934468dd5ba73 0x160c612443b40a0a01146856c83d) (l 0x488d0ad90128384aa3d 0x2c18c2489c7014 0x461244055b8a341fa1351da6f 0x23093502ab65b89201148d0af23b56a04d53885 0x7807cc904c 0x160b8e1da054d092009a5e84b8933fd10a2238a 0x5831849138e 0x2446804701236c6901c052) (l 0xb06309220283b44538a 0x998c2489c79a01da229c583d 0x461244e3cd008e118e2cdb00919e0e16b1a4 0x58318491120 0x160c612443b15303d 0x998c2489c79a01dae2dc483d 0xb0630922 0x48c2908536c23d6ba25)))
open T8 in private def ml2 : T8 := (n
(n (l 0x2463b1c51203406916ba23 0x7144811d861444b55548a3 0x16092354edd62f84f 0xb0630b8a0a4a9c429a034a0416b88f 0x4cc617144801eabd4022390993536c889ba88b 0x2c18c21484299309c23d1e1b7 0xb0630b8a0a43f0429a124813847a3c 0x583185c70ec714480d088f) (l 0x583184c017d0128f085a0f 0x38e1d814847a27 0x230b8a240af44721326a889ba88b 0x993400f426227 0x1d8130d22ab 0x98b8e1d8e289088f444148d2134 0x4785252e49c04827 0xe3876239424a9892826) (l 0x583184d021334aa9d6b853 0x8e4269bc458091f8dcd07249 0x71c23c7e9b454cb651c213 0x8c214c9083d57e6895c04d 0x583185c70ec71623c2995f07a048139a0 0xb0630b8e1d8e2c4785224c06826827 0xec09809cd20fc 0x8c248dc58850a4014c82d35b203dfe1a4) (l 0x8c2e39c5aa636814804126 0x583185c70ec 0x4c8ed3400f461aab 0x99144018ba050 0x7caf0a1 0x1608ed24e068d29fc 0xb0476a263005f51e2481261d80d213 0x918ed24cb656bb8a0125d4a19b4) (l 0x13248dc705224c8d43081b 0x2912401668034806 0x3b40d077 0xb0630b8e 0x22c2801b 0x46171e020d208f242b5dc62134ceb480d025 0x1d869090bfd 0x160c61) (l 0x8c04d14b89d 0x2301a024c23c910250108880d388 0x8c022d4b81b 0x11807608f0a4334282a9 0x1180d20ec24648429aa7 0x11809308f59ea5c90aa6 0xb2d481e270e5d62d8a20a2688509cd 0x4603484987638e) (l 0x1a411ee3c9a0080fa06911ad7 0x16088f88a4d01290b402b582697503e57c1bb8c 0x4607164d14b8a1 0xd208f52e1484e389 0x8c0690930ec246a5c29134 0x1180d21261d848d4b809 0x1180d21261d848d4b934 0x1180d212688a48d4b8084483f42ca23) (l 0x8c0afc7619e11e22dc792352c4d804a23 0x38b24630c07aa7 0x2bf246025c6851 0x348215c7923268014292d7852839c68c30a03f007a3968c040c40a2 0x15f92611f11491b87012e34ce01a5b08e4a18fd 0x4603488f4930ec246a589a009 0xb04d20ec246a5829a23 0x23dc7a96010ad42187d684860f184d))
(n (l 0x2301281d823dc792352c020511215aedcc0d38c 0x34867847b8f24614d1cad7852839c6850 0x2bf24c23dc792301014d6c239444e3428975 0x4603484987612352c4d429009 0x582690930ec 0x4603483b46300e71ea58f704d092c39e20152402f0b9ad6 0xb055f935244e3d4b15f26c0dc1c88b03e89890a23 0x58269093122) (l 0x4602461855381b 0x2c124c23891ad359e1842901b 0x8eca0ad92ea3f421809 0x91b8b88248404aa7 0x5826909338e 0x4768f5c7ad9 0x2c13484982901b 0x2301a4246e2c9029603463c73a235ac84db2c4d04e5cc06009) (l 0x58064e30abd 0x160461036e34c08857148909a936 0x1644168c80a021 0x1184d28d00366e0a1a0e56c254db976 0xb011c461342b646801b 0x1185c69760a622d40809 0x8c2e34c017612a6c44711513014c45809 0xea0344801c93726645c0310a) (l 0x2c08c26856c8d0034601fe2ba 0x5808e2309a15b2341c683d3000ed5b3c4 0x8c2685c69801a0b65e2098 0x461342e355d8d0 0x4613005f0bb17a138af0570c6012344138cd3d4f01591b7 0x46171aaec04a3a0a64344723d 0x23098041cb6476ad4 0x1184c017c2ec5e89109c5782b8048d156c254668536b8ac9fe2d9) (l 0x1184c01762f47b94900801c345e20bc2d0ad89a9b7 0x2309802ec5e8070d1788238b42b6362d70499e836c210c68ea 0x1185c6abb 0xa3881a2a9906122 0x4615270316cb8f 0x8c2e3549934 0x71aae893293714e389a88e116ac85e8ec 0x230b8d24ca4c0dab2) (l 0x8c23451292111e14dc7ad9 0x932b244c48d6a38e 0x71a6d45104c11e48d4b825 0x2309b50a6e3d4b923 0x36e3440aa3d 0x2309b50a6e241e8d1 0x290a21d814075212 0x230aba24ce2cfead3) (l 0x574e256938e 0x4615746ddae17b716149c488e 0xa423d48122 0xdbaa80a5185c488f 0x1185c69b7 0x1185c69b5012238688ec20b04e1597c 0x46171a6d40488e1a23b08297c 0x8c2e35c42b20121344717a) (l 0x1185c6b88564558210ed 0x8c26d94bab200a109401231f803dc7c12 0x46171ae2159156 0x230b8d24ce2d6a38e 0x1b514455e09923 0x1099803fa14d1b009 0x2666d6068835a48d80a84d 0x230b8d710ac847280))
(n (l 0x8c2e354ba7211d0115806182448cff212 0x238410ec 0x26e1480e122 0x1185c6b88 0x1185c68e947a024da853 0x16023d24f0ac818fc 0x46171a3b4738e920a84d1e809 0x2c026e24cab008) (l 0x230b8d0127f474ad5 0x230b8d1dab51fe2d9 0x230b8d01206d1e861 0x1185c6860 0x8c2e3476956 0x8c2e3476809 0x46171a3b56cad4 0x230b8d1da14d1e9ad) (l 0x1185c688e 0x1185c6c2b0a4684210a2 0x46171b0ac290a3 0x461 0x71680404b0a22a26169ad6 0x4460f40d013 0x4738d5765f09103d1161f4092d95aab2d6b84a098278a1ac0 0x38d24434090ac1) (l 0x1c588b52e50cf43082182310f8bd 0x3d240b011e815 0x2bb886d8c129ef 0xbe03d042b002523d6e90a85ea97072464df238 0x4821 0x1c745f 0x4804 0x4806) (l 0x4835 0x16407925 0x14c04923 0x780a 0x244e07d 0x401e02f 0x1380f 0x2704180f) (l 0x4cc4180f 0x248e0fd 0x135689e9 0x135b69e9 0x136119e9 0x268d9 0xe1426a6d 0x1362ab09) (l 0x15f38c 0x1c62bc 0x1c62b8 0x2d7426e3511981 0x14cbe809 0x14c049eb 0x14c04bc1 0x14c04b0b) (l 0x1840d927 0x15338a 0x15538a 0x6cd890b 0x6c8591c 0x6d426921 0xd0c26921 0x88c9084d))
(n (l 0x134908f4 0xd5c2697b 0xa9c26921 0x26848 0xaec2697b 0x783b 0x6682f 0x24d68fd) (l 0x247ea1b 0x25f88fd 0x247eb3b 0x24a08b5 0x2544e02f 0xb047b9ab 0x6ad1e8f7 0x6adae8f7) (l 0x865b98f7 0x149388 0x1c428e 0x1c72d4 0x132382 0x116d9c8f7 0x3c818f8 0x1642700f) (l 0x141386 0x10adc3239 0x57407952 0x1f4b84 0x24aba2f 0x24ab976 0x24abc05 0x24abb4f) (l 0x2626ae5 0x260d9c5 0x24e2b65 0x6cb2976 0xe2d4e8f7 0xd362e951 0xe3558951 0xb64a8a2d) (l 0xe211dc2b 0x1c72d8 0x38b03449cba293 0x1c645d 0x1c62b4 0x13a384 0x1c72d2 0x1c72ca) (l 0x1c72ce 0x1c72d6 0x184c081b 0x22c4e01b 0x22cc781b 0x1840d9ef 0x1840db0f 0x1840d84e) (l 0x1dc08084 0x680a 0x1102f 0x1ac2702f 0x1100e02f 0x23811077 0x2883b84e 0x1115c420e))
(n (l 0xa5c9a09d 0x22c0da97 0x1548a3 0x716a5c9a0a1 0xc206d53923 0x18025c7a976ca068138d13d6b58d20ed 0x690474417164814b01a31e84d6b223074a9c918e7 0x2721a02280d2d5) (l 0x38d244341c7ac1 0xc017c4e44881e88a61c5e96038e 0x1b87161104501b3dcc396019371e2611b936 0x8e2f8e2c6808a036c38c9b8f1326400a1b75a84c91bad9 0x471802f8e2c9103d11406cf730e58064dc7899 0x239c68535764891183d 0x1601b5012c291eb75 0x2382997c34b1140493531ee24d69fc) (l 0x8e0a6600be2aa24488c4cac036ae3c0a00926a83886a3c 0x470533005f155122446265601b571eb380a009074344bc00e 0x298c6078b00d2b8f02a8f49a8d12402f10f805 0x11c054db1332406c4269e9 0x8e0a66e1c59224460f1602a736ae3c0aad8 0x71e056159fe712480d89b626663584083 0x2395da01580e3c0aad95788389a920 0x8e71a5f139126078b04d28093c2c295c38e) (l 0x498d29ee71e6811e8ed 0x223078038689e0 0x555410e106e1e209e1240134efacf 0x11c4d40aa3d340e249019d88a7a147885 0x239c6922446b04a18155504391eb8734078586120 0x239c69264460f1609a503f10dc4921 0x4738d0a6aec91223 0x38d2448881eac1) (l 0x4738d0a6aec9103d 0x3c1a2d0c071e0 0x535aab00da99f88ad7506009 0x1b4582e3876926 0x11c14cbe123582e3dc4ad9 0x14c91c451da6396ab43 0x14d609eb6e5169adc43 0x4738d132e3d1aa396e63b49381a07a2162da1a) (l 0x11ce3429abb 0x11c14d5d1224463b0c8ace300265ba8d119289187237 0x47053574489118ec32222dc4ace132dd4688cb19242d12455 0x14c1e30f 0x23829aba0883b16b388 0xa663c76297106b50073892404d51b42b5500f18435c 0x5743b5c4a97 0x14c1e181) (l 0xae876b0e3007b9c79b7 0xaa8911a4 0x11ce3429922 0x53098a484c9b9 0xa22466d42638713317565839 0x11c3f476ac034aa591135a10ad74d8024 0x239c6853 0x11ce355dad501222d099230ec028bea3c) (l 0x11ce355db8e144af8458fc 0xa4d0c048fd 0x1c6926576e3821009246558d288a07510c6581a 0x38d24caa9c72bf 0x11c149392d511426553a13 0x8e71a4995db8e 0x2bb7171145100946e48d541b7 0x9344546e48cdb23c))
(n (l 0x11c84d1eac026e7111201a04ee25c3b72 0x8e71a4995d80941e0f55f1231a2aa0db1b5 0x23804a232464d4fec43472a5dc488b 0x11c4995db8f012af891b0f6ba8f44aa93 0x8e24caed5544501284d1ba2307848cdb2c0 0x71b114c98093d668066a93 0x239c692688a289079353fa48d6b1b65826811c936 0xe34d0388) (l 0xa46e13938f1448395f122 0xdc38f36a48dad2d5 0x8e0a4499c5b8f326025c4ac126a48cda2be 0x24caa9c780941c64091abf6e68e47398f 0x8e71a4995d8a2 0x4e5804811e82f 0x239c692671e0245a01a1dab611ca22 0x498c038f1465f476ad9) (l 0x11ce34932bb 0x8e574e381d180 0x8e71a498d2b8e 0x11c148932ba474025078ec 0xa4ae85120f36a3b427980 0x238292ba47402507a2336ab009a8270340b940980 0x149c5abe71e28907122 0x471265745f51d38f012838918270346d5ae180) (l 0x238291265748e9c78a241c138139b5 0xae89aaa9 0x24c5f5c5b8f14402405a811daaa109a232466044aad9 0x1262fae2dc78a201202d408ed100aa109a232466051e02e 0x11c4995d17d71e28c769b5426b480782e 0x239c6926 0x239c68ec 0x11ce3404b8e5820e8079a1) (l 0x38d368889a13f820aaf0c7b8f01ea042c2bb 0x71a49c76993012a15c783a01ea055d213 0xa449c51ad959e8edc4827 0x4738d 0x47126 0x8e426b5d0d08b 0x8e 0x98) (l 0xed 0x84 0xbeb8d41ce2d49aa9 0x71ce34dab890a4aa0281e3 0x12634a4da2e2ab 0xb2c5112634a781c380e0101f4dc12152c48c3d814 0x38e 0x444) (l 0x2ab 0x38a 0x30a780638dc07c5a86dd48a38 0x18504d3d41f01381a05cb00dba3d 0x497c614f00269ea26864c3e0270340b9069a1 0x930085485f09a09c20a57c1e81a34a134f51e82ea99d00a0f 0x52e4980430a2f84d0d284d3d45d533ad4 0x52e06826a66) (l 0x3469426974 0xa5c9a36c 0xa6d5c919b5 0x297 0x2a9 0x283 0x293 0x291))
(n (l 0x8a 0x281 0x386 0x5e 0x9305304e83c0d120 0x5341e484261b7 0x532426d91e9b5 0x1260a683c90825) (l 0x5341c8f0da922 0x9305304e8391e922 0x93053 0x1491ead9 0x93025 0x498d2851 0x126 0x134) (l 0x1b5 0x223 0x343 0x3f9 0x124 0x15 0x104 0x122) (l 0x1b 0x12e 0x1b9 0x347 0x1609a1 0x403c 0x8062fb6f 0x117db9a1d) (l 0x7859 0x29809 0x7883 0xba042 0x64dc6abd 0x142b72 0x5804 0x128f6) (l 0x945004c 0x21266 0x128f6 0x138fc 0x78bb 0x48b5 0x100ad3 0x22d2d5) (l 0xc79ac 0xe355fb72 0x201287c 0x14851027 0x109b71 0x68dc6abf 0xbaab9 0x16aa11) (l 0x4e28918a00 0x1a5 0x23a 0x2be 0x191 0x2d9 0x238 0x236))
(n (l 0x375 0x64c079756e686c7e232 0x9 0xfc 0x3c 0x8bedcc2ba19 0xa2 0x53) (l 0x25 0xa 0x174 0x2b9 0x38c 0x372 0x45e 0x193) (l 0x6 0 0 0 0 0 0 0) z z z z z))
open T8 in private def multiLits : T8 := n ml0 ml1 ml2 z z z z z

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
(n (l 0xd9e814165c07a78bed91a80ab64f22d1bf347c2c9829d9a4f20b36e4ccc6b0176026cf05df2ef55c8b88163cec2ef10e40d0b0a0b160a36e192c82c39d743e9caa3bb4380a22613c7803484aa0b06ee90a4b8772bb843302bf8a4057b17019815dc122825dba01061d0282b980f4b02ed93acbb5415bdda21f461f3e1f361f2e 0xa35f888f1407a61bc2d98d64d4ba04d20b5e58977ebbd441218b90424b264e2add3b8ca30b56a115069d647b3f86813e13b95e1258150c8f605a70faf1c42650580b462436c97342083b68f14167c3eade0a26112e84227cc4c1041a2855730c21965d1da4877edcf010cfeecaefd5088861e85c8f72834123b84eb28ab0b363 0x140b8ef1d0fc35129dd58d00370af7957730ba410c703efced24f9b81442c282e1a884036c2ad85c3066050bc13696340004bf90f6e3b893e28458d06c39008af197886c044fd1087dd89af0b7e0cb7695cc1311842dd81d7f4c4b55302dba88448eccc0fb72c6816000db825fea63ecca0266634f156359e4a874026cf0401b 0xd1655e521392c293e05f306c30edc02825a00f889d361bc9d5e4a24dd94ef2a1110c3d0b91ee50682d5805da21f750685148f809a82f782f582f382f182ed85df05db05d750c82e9a81416ec7e799ac2e79604eb20b36c99f9b01f6b53f6a88330e8645e268000f1d27c8283f2d1d02e587e384b7591512bc84f809c467092dc 0xce4c1f05827220a0a3951a9203a4221e620c163cd0607000f4620bb7903c605db061350cbcd47a21a98f2ee78ca316e4a2d0fdf2cabcc5e523cd060f3a4a2d110f31060b1e68ce70c0e1fb61fae001c7e98301855df9682ff8f670bf6bb0aa02fb9d85e1a26112e84227c59579484e41a1d3001e8551e0682ac001e3accb9a05 0x61f0a003d1700d8eba010913c513abd353609324f75436e3bc82fd80db54b28d5299789520bd251f0a405c7812c28743641f82828f407a7857a2a086e8c98186c07af28ebaf4126427501412d1e2802009b61bd6254186172a8c905f04f499aa5845e041704b4efaf3d7903e8eca1484ea02825a3c54103c3c6348f6e2c4952f 0x7b433685ed0ada13b0c7617ec2fd8b5b01949ad933b2676846c0ada0fb16762cec59da0db16362c6f8ac09d813b41764c6f524c6f424bec97d92db25b62beed2046c08d80dba480dba080db9ce35e3592bb2576146c28d851b15b6826d03da05b4076e12476d140364a6c30d9ffb3fb6a93f7618bc18ac092a452b5862706230 0x853bc8bc8b17f650eca1da2db17b62f6c5edaa5aa5aa580bb017602ed15da29b44f6896c3352836192927b0c542ed860a4fec30527f617a93db0b949ed85aa4eec2c5277615a86db0a9792e2ac35d86bb0d7688ed10d869b0d36156c2ad855b0cf62eec5dd8abb157687ec1550cb60a2a1db43762e6c5bd809b01364e6c9cd93) (l 0xc407c406c405d47a0b6e2026201e2016200e20061ffe1ff61fee0b8e1fe61fde1fd60b161fce1fc61d547451cd47251c547251c547051b946d51b146a51a546951a14665195465518d4625185460517d45e5463654ec60d8c1be0be0b01f603ed17d951b29f653eca6d94db0df652ec0bd949b293651eca3d945b28b614ec29d 0x6218e2186217e2176216e0c9e2166215e3c110ab05d7064b796885383238851884f884d82bd884bbd64190c424c423c422dda2210e210620fe20f613d7aa883b8839bd4441bcb0a0afe0bce0c7ea2d106b1067063b1063096882f882d831b8319bc84415c414c413c412c411c410c40fc40ec40dc40cc16ec40bc40ac409c408 0x30e23060cb622fe22f622ee22e622de22d622ce22c622be0c5622b622ae22a6229e0c460c4e2296228e2286227e22760ba6226e2266225e2256224e2246223e2236222e0cae3c51113057705cf2c0bb74443ceba2216ed906533b08883a815de2220621fe21f621ee21e621de21d621ce0b3621c621be21b621ae21a6219e219 0x123b05f305bf12371233292a198c48bc48ac489c488c160c487ca02921b27ebdd2242e24264f1490789059e44481c9ba865f120311ff11fb50688fba93447cc47bc47ac479c164c478c477c476c475de7223a6239e2396238e2386237e237678d11b711b311af11ab7ae88d388d188cfa924466c465d46a2326231e0c0623162 0x8f12f712f312ef12eb12e712e312df12db12d712d312cf12cb12c712c312bf12bb12b72e6a4accb9292af2e2a4aacb8292a72dea4a8cb7a85af129f129b508bbd44a5de1a2526251e59549459645eed2c8a4a1cb1afb0bb944a0c49fcafa927b12771273126f126b12671263125f125b12571253124f124b12471243061f123f 0x22796278e2786277ea1513bb13b7067b13b306770673518a9444ebc4eac4e9c4e8c4e7c4e6c4e5c4e4c4e3c4e2c19bc4e1c4e0c4dfc4dec4ddc4dcc4dbc19adeca26d626ce26c60cce26be26b626ae26a6269e2696268e2686267e2676266e2666265e2656264e2646263e263678513171313130f130b1307130312ff12fb05 0xa41bc4451fc51ec51dc51cc51bc51ac519c518c517c516c515c514c513c512c511c510c50fc50ec50dc50cc50bc50ac183c509c184c508c507c506c505c504c503d4720d060cfe2816ef9140705b3061b140313ff13a962543adb8ef276505ff05f713fb13f713f313ef13eb13e705eb13e313df13db13d713d3792bbf44f3de 0x43153f153b15371533152f152b152706931523151f151b1517151305e30573150f150b150715037a08a7f83478a7d83458a7bbc24177c53cc161c53bc53ac539ddaa0b2e29c629be29b629ae29a678114cf14cb14c714c314bf14bb7b483438a5b8a598a578a558a538a518a4fbb84eb22936292e03d5108a498a478a458a438) (l 0xfd54197d4a209937166427a79105c9a0f023d9008f0152882609e9e442800f4192c68f8d5864f1e0809fedd069b09680a1e08aaba6c12682f924f41aa580cfc16097b6ca932a45955b3dfdd559054fc20aa2824501a5c853cc15ea6cbfb687c718b421ec23d53c6a8e5eba07120001f2f8b029a7e7a2aa62a9ef05154b154715 0x78c0a8b60c30b95464813d17c4cdde4012405275264029e8248c31b9d741a9c07af7915c141211b24103e8050bc13696344cff9e84b478a61bf3ac337bdd44f2830da0aafbdc5e92a4d06872bfe28a9294351923001b71625e50be069f64858b0cfeef964464fce4c189e9336b7c02480a556c6778c3b81de4f594947df84c6a 0x80217c8f56935252e45804a4917c0b91fa86af239e51d2ca706480cd60d664ab74891ac58a078d51a80217c8f56935252e45804a4917c0b91fa86af239f920a32aee2ae6a55218e19dc2920ce60cf679109ebbb4b3a0b87baa490048f963f5430ef20081a4c1aad719a3e1aecab78ab58ab3b6e120430010355bc14558d19667 0xc9e4141e1543a2750a08b80086c91e285c9b8c9734152d62fd453601d7f2119c3d9170010171665eaa6c94a2098e187589e9a2c08dcd054b00dc5001e9e04199c18fcb0aa2d7a00d064c9e71e54b37ab00d1690142e52e9e4427a91d5674c9c9eab5b8142c018cd912135501a3c546ca5d86b7518bcb4194cec2ef10a078d51a 0x486426a89a924e1705022ea8d2c3aa49b5eb1328eaeed282963b528c4e44c3b44b2aa1d4d0e6b218198300cae7615c629247564f82d52e4f55adc000a08b80080b809a009200be13a8321a8f4271e15b70f851f2863b63581ff372682a5facb242c5fa8a6c2d6ed91e140c1b62c49ee47ca55ed47a15b71e280c290a97eb211b 0x402e00829850a44d450006a97aa56aaa0a04f1aa46a7aa3f0152aaea162d30b22027efa3abe2d57c8a0ed12aa822097afbe9546486ab27d005a0f070152dc800d54e8b367d1adc103f08328a09140697214f305829b2e342b60ad9a10f611ea9e35472f5d03890000f8c5a3597c4676922957b569561534d86f8eb7515a458b5 0x7c00fc167c707035d8ac19da5f811b7e7efccc1097e14ce3820aa8ab0de5c004506f12a52b14ab38a9aa9462e04f5671400070a161fd52c80c01321899288ca993ce425f3220b208aaf2a79d05c5a552e9b455d07ca2afe558f7aee849572641048c3855a127c15001f9bea5c1e6571b98adbabaab212807e046df82651a2eb5 0x141dca5209f4f20919140f953e022a95aec42e06c70a58c3e8af4aab0098a0a7974da6694b200c0f01505f53e92a8a695328a0477a9ffe1b0cb1649c48a3138eaec1b7aad6f8c4aad9eff41bb6aee2c90a42a8eea28a2c801048000e945859c8240437a17a4243d92db21689a0003d263c26d0b0a1eafa428914c0d7e32d7762) (l 0xc5d8351e367d7c8104521f422895a8782b2e1b3f62a4286cb09be170363852262d368b207cb4e213fc5045904a57991468b823be1e0fb5ee236bc7a5137ee34d97a2f283c2bf1a31bc62d9a3e564c563c216d9e80ef5675403721945236c0b8562c68fb55fc4a2cf2d947852b0ea711b5eb42b16bb1535550517d55258d5409f 0x5d567554f5a7928fe51825f0d2ac2a1fa8a0e170ad183618acf80d5c78b9a9b0aa5ac10a351b60a0e5902a2a8a651ffe29a8baad62b60a2914f50fd56b747942e3cc9632c82932428c179458516971e1b0a2400d53dd500552d58450f0293ed7b88daf1e944df0b8590523e8b920acd9a2fa75070a202878b08286cf01de99a7 0xea96aa45c54acea9ffe982825e952b6ea690d852b6691d546364a182e4352ad6a862a7ba9f494b561143031c7a121ab7210a2c69365750aa29a4351c36c949295a95af264820d7ac76a59328094af0aad284256ac3d3823fe80ad38cc1f890a1806ab2dd6f035eadbab7029126cabc0b2054a65023eaa15a1fffe906a00c14d4 0xfa80601506043002198b3420c50ed53e0d467d64952181aed36018360aa62bd481445220f954e51e14b20a4b372684d8641411fde0570d360adf861ff1530de56ec1616a45917204c1494f853726c492a2b289ea47bc28a013878a19011dd300ddb052b6e047c180648607ea317d32828fb8d6b74d94fe264a7d25514d22811d 0x6940191912a8002ba694540415cf2f4033c0cdbca853507abcca39d409987f917a0de85ebad897633ea01fdc62839a3ee1c54aceaba2a572d2c2b2eec9604bb64d8ad6969451a918173d036c52d4d85c784da51945956416667c299c754962a561bdea53f5198bbb13e790a7d03be9104a02c99808aaa4a571cb8ba8cbb10b8e 0xfa683d4a171b64a2a3c290cab42b16af5a098a728042e4dc2c83c28a4a5c3d46f32959b7455065675555553d72432583aea5aa98aab2c64b1aa86d301aa8b31e0b2a2418453614aedaa04cc3a7c67d7d036c52d428f2bae95d4b8f18f61705959c86c28900c554b56117d20447355a5146a46069f536a48446a223de639ad429 0x7e415fce00500c371802524852a5b515ef15eb1180dbe2bce0e7656ec36daf254abd407ca9155c0e3647ac4cbc5644bb48abda81ca9b2920af9047555957c25caa409a52483e00754c951a1d7ea24578c367aec920f52986be9a28144439555553253f8052a94a81ab06a9ca8a00d6e4294c654881b5c9b2fca864db0aeaa0ae 0xc1bcd7920a54a83e548aae120b13a9a8a7d601780ca7fa8487fa1515e4f9d176e010dde0dd60bf6f993d8a27535149354ab8ccf6568d6871c0576cb972bee19769fbe85a482a151af85d4105398be2b00b1b2bdaaf42bc0a4f2adc90054cab014a8e25001cfe469abfeb5186e716cb02aa42a01ac2028c857eab01d6232be644) (l 0xa68a017b954700ac84b1aa9bca7303738b098a548c0483200216b21c2beb0b079f2110a3eae95a942680ba33d6b3485465da7eff4a781403f27956e41beceb09e55b906f77d0a76118a336e743da9c1f5c10aa81644628b8c8c5d72c165bd6f86954b451554243fd02a81150096071603010a57fd2504403c0dbe2bf60e761b6 0xccf9550553b58bfc23ac93304b58d6d800f7aa50e47bd0e43c1013f5a1724032a6aa49aa80aa1234ac85b2b749d9091a1580556d53454d541351c86b192c6ca6aa9e67caa76b17f8470fa961b432a42bc464da86ff418b01296177e714a886a80237d77e0aca9d7d497140c21855f24245ab75801fc85a342d54b7580896a99a 0xb9472fed40f3802bc7d17a00c50254703fcb0729d03094f85815472e3558e5575555281146e52a54a94ae0b0f8564542fb116c20007a950abfab04aba206d1ec2508e1f05f5a5cd084ecb4057b00691202a001f94e922792e544015c05853514445498592bb0299568ad85301953c00654d549350255355841092c94021c0033 0x794ab455256b00824b11820f2a5237b2bf6562bb82c55475ab51ede6129e68762d5e8129015e153e560c57689fa966a582a92a5b0a250716c60ea29d7f142c2fc1457ff7a371d3e52bd4b60388aa560e5053dd60a505553f52714574610b753a08c183271562473ca753114af5251f725e91bac76a7a2c0eb55a079c015e1382 0x859a838af420a83838b25325592170aa47a088b8186a81a8061d584d7d812029d445f04330155849545528d5f14589c0faa06936016a7b1425250bf1032c54c21072c0703160adb281db1280b2a84a9a176519037601fcd1c42994f44a063299aaa6a94ab082c14bf9a06abe14152b554807c2b17e49b872b14ab45917d63a51 0x8922de9535d1925651593500fe3d502b03f63d6ad607fa6465f42540391964a58eb86d537553d4aa50dc65afeb3435657535fd035fd51b5f17fc20bf9961b85951c55e97442109844a097553a92b3d9c00ba28ca0ba97090b4191842a00106154752954d1508141e49a3da2c09f00169b0b4120511623572fd101aa4814455f 0x46055215495299070b3b05b507c08fcb158b1d83e9901eea242b215abd63787c87ba893fa56a509a168a0ca998ab724600ea83ca086c3470df605d4469c3bac5ab1657881554243fd14ca1c2cec16d55703e047e5a2adc819533141d5460f9207852a1284901e56495bb5651412d98503fe42528cf300fce95165374ac8b7ad6 0x8507c2b30b0aa800f232c94a01fc75c36a9ba819ea02a848d0ca59d9a97ceb20f8ab7aa90aa4ab742896bc02cb7e2000e1e155168ab720deefa14ec289466dce87b5383eb82357c19533161003aa51adea233f9270e802141f0a003bdc8585cb8dd2b22deb5822488ef9e8b212a18b8e37e0ac8e8b8a10c1848d0ca57c9a962d) (l 0xac858ec58dc41122fdc7ee8821002b94e87cd383e802b82b8acd14591fe24f844a810bb5078cb01e5650af1ba48cb252815ac6562a008507c2800e242be210a3a20e8565629d67886ed42255314a952cb7b160a92b59207942255314a952c66fd91ecefb06238dea62b15e212221681132fc4324a0ba078e27aa6e58bdbf06c5 0xb1a8808a062a98a022844a611035bd7f09bb508001f815be89967eeb807b80476400820ec8e811284aa5dad7c650af0483b02d8112976ac62ea593c9eac8efbd0f9a061072aea8cdf0e069a99fe810796f42906e8a4aa71eec12807034d50955afcbe5ae01c3c3969d7232c94a42383caa42a04a8844aa62952a890750713660 0x8aaa8a2ba30858fcfa27e1fc26ed613f10810003fe0812a96cb1d05854015c380294a3b0581b4270ed0cc52f9492795d5a35addda17caa52aa8a112818a8e7c40ad960b29c5c4f02b6e564a58555507839400f33fd4950757530803818cb1195ea8ebec6faa64941740f150f3cbb0cab2581c5c3b1021b00794255490a42a98b 0xe081164a591cfba311dd6f9994a5e2968a0ea8cea1c289ca28ac98df14005b579130d7a91ea3d28baab92aa2aa9a8b49764fb22c97fc53f3fb4f8a07544a071b658471fd2fe53f010810003f6f8a51241643474161500570e00bc29e81c2031606d09c075b34d4be55dd485924fef015595d5ee541bead45dadec77056a91eaa 0xdf34000d2af48001820f20b2d36f62b72b0aaa6aeb1958b2bac94ab5b9a6a11aa6b31956bffa075239b03b659ed7940e2b8004b6bb2ae13d2c02ee9832d97fe4877964f044a12aa94a9a293f82841c0dd9a6a1d6d5352cd518156a1c8c5822c968413a0383e68af4bc234d4da13854d753fea025523ff14fcfed3801a8f8a0e3 0x1554d5e7603aafa0b338b318b2f8b5dd705e15803a03801e52cb61f151edc2ab2baa40e41a12b5a22d1467dceca496bb7013a2b83e68805fd91ece54a57159a28b23fc42c397953f2cae2bf65b2b06612ca6cd1990201a7cd41cac10f8c42081decb6560caa044aa62a128c21f08e9c20393821f477632a896a1decbb559dc42 0x9e81c2031604b1de198a69a97ca7c2a98a54ad4731924e1cdc29a0e5c57b94bc5ad517fe55a8f55697208068378e4c249197e4a52950ac0f14d25a2fe490e75f149701611005708e82c2a90b006e0cc5d48cdb42521484249c075412dbe80e6646fdbe027b5e14741614e81b87cd000e0000e5e90003041e4165a6db959296 0x35d4812a29d483a94950554195001e0e7600262c94b3d9975ce1556622f2262b643c38f4ab92aa2aa9aa92a59dc0e29673043e11a8b9b9c9445564b1294b252abf811b7e0172161128b0a9561cec68d96fb8cc2355d95889cf3608ce5b6c3cdc22ab43966f3ec97b4003c85a00162cd63981f23a4785019195003fce23b02992) (l 0xf0a4100e3c598c92790b0654ca597150951c978b5aa2ffcab46124ca5a0de1d0c9c782ca1cdc0ea4d0076c12dbe80e6646fd18073f16871683038aa42967f2eca92906d1fdbe58c63a4781593b02994f4370941634010a0f8500dcd3554d4ab54cb425482018e4c2498f15c471717e681d50751c48408c1280700794d3552555 0x955157d92f697b5640b253a02b248b65a7c5a6c5a5c0bab7c43116932f68b25fc9370e5a3c7aaf810b00ef1f3c48fccdb5585800bd8c1614d391945d434ec02fa2cb4596578395765622ac255971b2df6a62a43b8ccc38514cc51d5eb740e2a16839f90547303e4745019195003fe3c3b02992009e81c2031604b1de1a6a5f29 0x5ec591964a533fd49529d50d4540b15280e20d5a380513f09f808408001f8b4b80128003e741cc400f9a1b163a0b0aec363b106d05812c2700ea1d8810d803ca12025552154c5d8d4404502940c542541d52d4e8401c03a38b518d35270a9a812a91d6e90b473039dbea482a2d14b257dd32eb9c33a188bcd6c87871e958e55c 0xb0002f86160b2c1682507b14752e059a9498ca5c0c6510998ad9523d065250ba23d859a29d4c41b4330195719eb24ccaa50e435fd1c376b5c22c916ca5c1b2be27e5032b27252594fe5034a2851081013e78809540f7e00633e20b0b5c02255e1001e8006c58e8a5abb0299568ad8533c24f034d532c927069615597165757b9 0x3167287a410022a10a062a12abea41555c99832ea5adc1c0c81a1a9e6a3d10d5b2d660e967c53e68725e82ea801e5da88ca10287bb2d568278c55133296af03fe33a89cab9aae55e0ff921de751fc5163800a04a96ab426e56ad6c87876bd48f51e958e55c961b554955355515935f10390194097ed646e105647101e4fd24d0 0xab7aa063c46af7ac92ade2c9aa01fcb4b0f2c42a1141961953f95061384085a2e204cf8786814632d11d04114e26aa99fe1d4c410aa38de60284cafa23f54b5f83a7b321042f162b5cd05aec7c020208a3b0cd54093d8b0bac38b0fafb02a15d2940480e20d5805005701b15d84741614f42e47b8430ba1b009579341954755 0x335763c152d54c506d50552d967cd7e40c23355f207572e4dc086341b0365a18a0b3935efa24e042a213fa4fc042040713ce837c415542df31c00dafa71628b6a2b0ae051e132a9ea792b17840d000361a140652f946216c702400b8d8f7f516c33e63cadf02e763b092d99ea551024c9bdcaf1b8de6b2c22a882aa4a1199fe6 0xfc042040270813882d093e12fed0aa67881283a04910553c9aca67f88be09059c5b5158680c158615bd5998af028f2f941b50795943741201d6cbfa085776388003e013d023fc82142c0eb57e13f01081009c204e20b421589f028f0694b67862024aa38de74a9fc91941e5090132a96aa7a8a8b480ead0aa3aa07a8c6faaa34) (l 0xb6b6601a3d4a10a8940905b6d5e231fc760046bddf400465102daf005280f05813880c2246b2a88408e23850a60ac30aaf15373595020448580d00854b6b94a6e4ff5269cc15059ebb4410761e44a5788c7f0046e000f09c5768820ec3c8940814011b7016d3388e10ab2cde808044006fa22532490215091bd0441d2a2a1f84 0x347022fc4eb26aca2a62aa14b112c4aa310897bac634105b9c0f29fc2b765b8c11ab84ad2ac3aa0fa8881d015ab008d817caae0761547c95095871429554940a52f55804550742b844b6402150757c5508586d442a940875f580acd4b6a83ac34bc93594e665c2dbe4d9c5b53dd6fa7250553c99fea503a988215471bc0206f8 0x99feb92848aa1725163707c2158c9536745961e598164f594d558508cd9f31d50c587d624589d4832aab88a29469216152aa8aa82818a112ac494224abe4e001d42d2d4c44f3384e103558928213c5a4922bd42f22dde270810ce04aa88a238220744a6ab82941e0a22a16bd53a1c07142d54a01792128b75935740d43c220ba 0x77b82084007638de1decc456593a1942bc2e066eb3081c4c5bfd531da002b009ea9a988aae1a2ffa2001d9d602787c5e5c52a6104cc062280272c4b7d8bad9e6e3b1525bdd3a05e41d8c123cfcff17f69243e282341ff96f34b5c2009951349a0c20943a0490702d7ef98eaa063e5809d51c064435faacb08d62950536a82f75 0xca40c20777003b1b1ed6f858a892806aaaaa4b2519f61dccc37d4c9d9916e842ab6cb5a2589d5150ede30800dc00cc5ea842a9c39aab01aa6f5960134d7f3f13986103b7801b823509d4bd50066fcfa603b09302ac143a001788e04ea810aa536828abf009b10110b155550ed6035512559d46340d726109237c548d1bfdd002 0xa584c135964f052122a2ea112af2a490ed639809369621020442750b155155557f39903541554496c33715f05a99faa36bea84a03c28d1ee4010c8ef95db35dd7c05cb5317c003f1840eee213d48064d550ee661bcd870b1512500d55554964a33ee763742155b65ad12c4ea8a8642752ef610aa70ea02a848d2b04f725f000f 0xf904ca609048a4e35aebc0f8a4f077509942bd9b408950208417545142950c15740488de5010f92d84981560a1d000bc4702954085629b41455f8f904ca609048a4e1075d6baf03e293c1dd48f70af611287809108424352a8a2ad2a318056398957457eb711655588142e50994235367e2b532550e588562658a54a2395ed57 0x5bdc078f905c3d5e00c782d5b2210a18afb8008eaf02e1f4488b877b427e5c2c5e6c802b82083b0aa3f0abd298eabe28f0ae3797070e61a58b1621584c254bcac2ea87ac44ae2acacaa160158c2455ed4226faa2889403c2708102a51108303c5781e14c8140ad528c6652c44ae2acacabdaaf2a1146540287a99ef13ac54a59))
(n (l 0x6224d100242d0b89be0e070b27c2e8420aaf42088264342b64b62507ab948df2c451e2842881996c34013c940dc07c308d12b115c9923d2c280cc58a69490832824027028702e3ec8b341e2858ad4c2882c46afa123d971b052a5c5d552709281715788c7f0784ca96bf902e2bc0f0a06399c0a96bad0e524874070304b89802 0x4b958764b5850f996421613453852a84402b8a80ac9633081c2829bafd285d6635a9c45754b93924d9723271e0f05812c270ed2030efe547e285713de17fd51b5f2ea9049af267e33558942334551658a562e58c55223fac2842d46229acb48154e20c00a60e56087c2746528c42d8551fe5455628568f85d6e97b50803e05ab 0x1a75acb3caadaab8a1cbcb2b862b8e1715bf11a15497c5e8165290477c36547140357d5f25e2b342cb6d3ad659e510955b55714c21242e6617d104201297cad6ff3002b8280654e0d6a672b8c67d4a5533947851894314c56299a4a5f2492f40843c380672e5eafd18ea15ac50a9c39bea6ea8037078343ff3168c15371713e 0x6acab6aae2856b393cc030dfe10958925d912f14283a831508ab8aa410b5c617c26858e2ef2a91c40995e80536a16940dc0b28b9f80218d8f4714031e14ce52d90c42e765317a012005c6c7bfa9931b36f932156b741523be5cdccd3d369559c5c70b8adf88d0aa4be2f40b294823be1b29bea6eaa38a01abeaf92f159a010a4 0xc6694206821a8ba78b14a706e58587105812c4081a28340314325241ed026458a5390b003ad618ad881b54e20ec1604b0d82040e943350688c2c56a1c2ac2a0ca83c0f1e6994a8234375406502155b557142b54555f2010d955f505947423401941a06caadaab8aafa888059688174b23400b63754ba390470f1684bc0852e8 0x4591c5ca2ea173ce21d024c4eab5f87ca22099f35172369558953dbd6350b0c572369158854e3c5236eeb2d265579e6355a142333fc85585102a9b3e88a984b26baa38b1cac5eb1a2c6eac1459005f16e86ad154c122a01927141e12c2708103650688daac0a01284859141c58b95b056a943e0c08ac5f41f54142e384d01c2 0xf9e0362afa200c60ef684fc8058a82829c6896a3cd962a00ce0f0ec8c5cf2d8410723b093298b94bdd843f26a975707934200f81b2d8683cd80319b15b20f010a52d61b2a2c83cb8b74c1aaf9150078251f413aa8dfc5cad12c2c5385eec21f93540974d0a42bac920e00dd63c5461e4c1f336178a5d4c5c28401b2a90128381 0x21e1f0ac4302c71f438e0508715268e301c20c6682e7a2ea311f88aa86415d976707db4cd5b75333d265117e0b564940050ef692169700fc240bbe1a2878ab0aacaa07a806a0ea84aa9128c671aa0452072e46d22b10a2ebac4a19a976316e80358baf8bad8801509b156895174830274312d8410aa4a515546d49d5248be83c) (l 0x554740047e025c8158a037b941c549f5789f30bd518113cbe821c173c2852109a29c2ad41210ba2aa11f4d3356dd44ac0f782d59250c951e50cb681d05dbdad61aad884893ebf31e24842f554e07c2b10c0b1c7d0e381422680e106334173c628aa865b40fc1bb6253a66adba8e2a218dbbf99210bb594e07c1c54bd57205629 0x232b1d2d9458557e472b182b0888655c917ae6c0d543d1ac40ec8f00b78489406c619283c2a0016ad422d8ad881d801f9c4258810d80003041e1ba87ca92161559540f500d41d5095522518cec5011002860a5ddc5502745dcc8ba1108aa86aa1e8d620761b08f01f2935e936c3e3c4cd85e2b62ae1a87fb3884b115509113c4 0x690404f8a16147d9458d57e462ab5b880afca00de5f103493e6e051001c62a20aad4e1f28841d15675ad8533c223aa1b2c54a67fbaeada2807eb184739a9b3eeaac78b192cccb1bac74ad90d1565530d4225ea978b7d4339f20ce17871e6f09a24a50364ba012e4caaf0f990ea8e02e55897e41783177f4265decf13d87a11c 0x9e111d58c5403579c3f5f09e1258107ab1ede5f6c2d79e143755a9c745cb8882b85331a17d0b443a29e85c84311b55fd388003e013c0398b9483a7e81e9df404153601faad0a102ad4e9128a800d50f48212456e953654954636f82b2520d0be85a20d568b59e85c136080a5a2be92d6a20680528b457d0405ae1006f486a4ba 0xaf0e80f662c145157e2bc13c22148f72f362f2e5fd71449f62f260d30080138bc98575f503d991045e3c3a0097037c3c20c0ad42a57e822163500d4415bf8916319b00815b950d952455e542341ebdf111241d3e2184fa801dc61167f037e935522515e1f9415a8b86294885027ea64cc7216a9439262535fc4154701f2d68ad 0x281beb03860272c17b317fbf9163a30889204f66c2221d45b726540438f85e45ebc5eac89a42917083c54d85a0447fa81edd00aaf0442849e4a0bd3b801847d558c903211c16dd948ad4bd18bcf852e3158ed433550b88d1c054a1baab599be5d16355f87a172236a5c1225dcad0ae379876126057d4f8998057479bd82b8a07 0x4ba1e85c819a90c36020af26912ac6ab42806a87a08152450a1525518cef501101a848af42e8251f209955e00c7338946d124832250ba23d859a06d04be346cce007b1cbe8e02f558d488529d004a919243a08f2d804954355a2d5930914a0c7081ae825001e4d0f4922848ab119fe1e2cb584693617aba965f298400eeaf044 0x2b538c6365ad81ca9e4b1d2c7aaf15a14c6514850a78abbcbf061280870c089e5f410e0b9efd2025c814e15eb2a01c43020106fa0fe02844828404c838505940671f83a1b5500c70b1dac08ac9a840a3186ea8f2c66a162ac8a01fd14bd1aa8eac7aa1aaacca622865c23aa848a5063840d7412800df42d1385d756d1403f1d1) (l 0xe39888a8527e50e40bd4a8366a8c284a88ccc194a70bdbb235392a28bae1965a23887a3bf6a167a63c281ef630aacaa56e147579500e230d404587205ea2e18e500dc4251154a67849e1e116041eac7b79e6a22aad8a6c024557bc4446ab1fa97db0b5e7c500c99f90167b5235e6a52314128c2870a1daad2a63ac76b1f2be43 0x9d28c601f98532bc4908622a9c668a60223c28fc6d1c81c60e8b2120c07059a84eedc2d8aa5466c30d43e189e006e3185ea172874ab3ad20a01fd14ba40a0caa68a11ab2ca90ac0eb182ee06cd5aa51c80ca0f7ebd0cd6d52acea4801a4a20037ac4462a808729caa940481c4793950429088a9b03dd87856e143a30ce21a9ae 0x678242ae166e086121eb1884a1d29e6a96aa8599ff202821b0adc8c504a30a1c2c76b1f28643b52f7e3dbc3755a54c757c91af2114e7cc29959a3c41f8da0bdd874590929da98b0b088f0adc2f2071962a9519b0c350f8627801ba0c07059a84ee17a85ca22207510d56755b140479b5701d44555b14d8135e122a50adf2b32a 0x272e100a0f9e9519b0c352f9e2e12c06e5c405b2515482957a10456507213c63558e50f960f8e19bc30584acea5f2c30a2e01eedfb42b22f8e2e082a8ce6654212610177afd19bed9ab341c80ca35fec45112a10023080d21c84816752f864d1177e47516e11b8505369984c803f8d558541180cf352c5ca50787ca710a451e1 0x8f5a0c6144927a1703036956eb2c6fd931e19a94e83ebbda509397080517db07cf2c0950202d8683cd80318ba146dcb9842a05f5d47acf42e100a0a522c8b741e5d63a9405432c18ce22297428da9505b6dcb80577ccb202b20a08522fa696b317db858d542e5858a7003fb283923c21c6a97138f01f5d9b033529d07d37b4a1 0x8060d11943a12ac70d9e80b1529500805f22c8b74a01dd5281b852a05fbd0b23c29c4af6543d84a0240356122cd91e0685748bf58adf388522866bc98f0a5d11f57b8932acea43090f01d50f4152a50a1213a50b1529518cb741f2c8322a08b2858017ca72125f9ce11fb459a1a001ec5f8c5f7d516727866a182848839559d6 0x5705d225fc3ef88010437543b383ed8f6f3a7ec04f0f99894d6c57686eaab861d30c898f3986b2c300f5d6653d1630590cda704d65a5ea0ef874a28ad0c330600c5ffc017c302ff620096ed2cd985b30765fdc38ecbf981270b8f4a11b25265409406ac9ac61c21c58b54da52a9042c6ca0028616ca152bf0ab0124d79eaabb2 0x8007847596d149d59358c3843aa9829b6a552095269dbb5409408a1171ba84403f7c54033d9577547543f38274025c8da0fc61108d2012680d7b82f13128f45369cc0b8c098c0798645b0822b89d04002546ea9acaeba984ae22b8ca6163a1804ae02608809557b5570602c79b976826324ac424654a799300eac93b45b14dd5) (l 0x80002153d63c506819910a6f2d0c189c2004f80221c2400029209d20c2d81f7c400a84daaa5fb028c0004d91a4024c310b6034267c3f7820f04ab837943f58f55029431da04cadc2910ab6aadea7b7e461d3d022cd19911f57e8100820043795800daa976e4d541d0a2a4428043794f80c43d3c00b8d8f7f50e1b0282a1de53f 0xbfca5fa824c0f82a4ff1f650c1897080fe67195f05810ca01aaca1185eb3a2c0c8bd4b7a89a85260282605565a0c08e228aaaa172bfaa02ac029c8ca885b1683a1caa2408f5ab1382bf0a606c028c85a885b1683a1c8afdab3884909940ae029c80452c413150b56291002255935cf08fad949f8563852280a3174aff1f670 0xc8aa1d0e957a54f6779d6515003dc652255c47a182ea926a02dc02cc712982b0d04595447d805f67c0935304e017c795c4d387015e3e08b2885b1683a1d2af4a9ece608c7c25222ca74a8845e149c3b4713c06722968a120e099d94526900d58508d01540143150c102a42026a479463652b350e5e85abfeb6622ad6435089c4 0x258ed0405ab1567a21bdfe187b04558c25bcbf41b26a5100e2fd08032b5f67a543dfe598a1a226a86a8cbe42abc2a312b39374a3ca8f4ad7aaf0a02bc1ffc2c23514c199e2068459442c7c31683a00bb1d2a7b3c0cbee238930dbec1754be4c3a528a11c407fb29eae0fc42a3411053e03123901fdc42a8f2a60bc74b8f4ae92 0x1c11c79ab08d035611510f3c831b341e2a58f5505500c0578d151026b41186ac62acd5f828951c51f1d561d005d8ea5cf8cfac3822d48950e080a864a202d9e12052f540c97256388e2390007d9490f5441601530762b54c359154420130544078321527f8fb2860c4a8751cb603ff080fe67195f0c1b8580681f01d005d9785 0xeba014ae56b968a570d803f40d903a4cb698ecc2d983b7f84005f48a39200c3300308600a681d0c683d38441b5e026c207c60fc4002551daac6edcabd2a5980002fc206c001c851e9451500ff62ea3438270785013e102e087fec5016bca8c42d841122d7c54d159358cf34f54e553a14aa42cab3fc9eb22280de33ba05b46 0x23c8a5279404f83af933d8c42d84115c2a4abe2954859567f0fd640940a3b40cd5c5525557a5349d6bc20823ec309e3c5cc258df7001c2286188a152bf0ab09af30bfcb0322f523885e15ea62abfc7d95920cd74513514762ea306773d28c49da204ade28f8aea2af4a19a9d6b1e11a4cb0c239bac1a082722e8274f4a882310 0x3f28554206c30de80041018e03bdae57494c3588003c4d36f0f986740cad14a10c31836400208be8624617c03f95ca0d6ce579fd56574554c2d9f2dc256e55fd44018a40f0c2bb344aea103323e59828c298eaf619360c4dc256e54803149b0626542305035b3a5ceaf26bcc040979268a0658345308328f81e947953a14e655) (l 0xf0eb11952a1035b3a5d35d8833351f0d11650a10a840947ac340f2a3e1d6232b4506bd834019643547e3d6a07fc12b34128081993aaece0c88340f2a59a1f0eb03cfa08420bccb0800159509c257ad4415ab34655065f990af0e08c590149af47533c4695c8504bd34327f623a9c901873179b0476626e02ce6728b2b58d22c0 0xb18707395a051ed48c519dc9074094624ed18d419a8f8aea2c8eabd2af8a292a94a4f28642a54327e5e1197002094094335008e00cef70cb28a240a0560d33056704241947c10024d4ab528d59d5a61404d916510763edc28481298bb23146a586860a2315025b494129fa26dbcd020dc8b29280802a396664003ece0f2a59a1 0x5500ce9548b3b9412832cbea118b547c0e43355d55f081aaaf8abeafd4806986a22c6f9538d9609383fa987f0dbe40abce92a083f5a8a31540b4e03d1a2560543c58291baa91289a84251b2912ab69aa8c12fb2860ca8027087195f32e004121b0c3d80ef10a6fb7f8fb2b24033c19d46de2987700030c88b394d1502508ab26 0x3c023907c124a082dd8e106749f18e43028e47cb1f0fd63e2c00a287a38f81f141943326c03409af7b971306f6033c3884d1e5012649650721b0adea86c38b00801c81825a28303882e540038bd8aaaa801f5189cc8cc20e42a0e32bdca051800cc80200ce0dee8559e120acacb2191aa001220efb96b5b08f5415534568c5 0xcdca0efa3835dd56490a9915d455500d35548bc6b0bdded5a0d4361661a548adea865ac6a390195598f815d4421982188f188b5aa9b3f46d51a5310e708620c5ca0ad2ceb9563e2815b205e565159486f1f03907c51936c37972836b8305a29425a28303882e540038bd8a20f8f81f141943326c03409af390f72cacaaaa837b 0x48b1522d8050ed45158c55920388d9501161c8131a45048047f5bf8113c54ec554c88b2ca91ca842a6eb382944b5a1a316144318280629425662568d4720f823d4cc189b232a0002c66bd4fc54017ccc6895d755ed6a943917540e2271312bea324b28f4a9a8a6bab44a6175c2c218971893002bf5003b8c2002a06fc0009921 0x48cef5a1a31794a287acd0a48396403108d40191f08a5221635592159818a3338f6c2b5d476ae42dacb9463c1a800786c7b964e2b067044a916adead1c11958e58d150f5631406d9160d471d5640f8a3faafab9a330948002c1b18f4f6a88472b0670452c66ac52b78ae82ae5f308f558d5313e1f568c04ea035cdc3c1695801 0x2a8681f0392645611d1d415ab6524cb3ca92eaea2850a2832fb84f0814783493e4a44914e4084003c822facf026150e54f5452552cf5926b6007e4b2974b82232ace416218000099397d98e6fe354a7ba9e4a262c60aa47e466107215073d5f75028c00664012ce427272c00105d45a39678007ed992965f525150e54f567651) (l 0xf5d275a4d4c598c578427bb344558e563544858c146776b969159cb8c54e9588559058a550f5298d195ea310d96409352d061a8684190f81c8c1a824a72d2450e8eb383d642a8681f03918350494e5868b38391cf51f03e0194d800f721550ef06f706231b6212c35ecc558c53a72d9ac125ce2d749a0685641108b673638684 0xcc52000ae6c12b0eb07a7f54882402d94685e6290026db5470885b4920318b07210a62d940758685e62900460d5cc2405bc0ac0b654fddd358bbd115639448530f635bd657598c467a1153215a9b553d58c167a500fe8c00d7370e40ac168073bf002c47d2f474d43234aa381608a528d4a253176316e2ffc684038cb9a01be1 0xad13c09d544d542558c431876146c1b8ae498a7c2345166d507144241a9583196938050a84f8308822c8ec82280d8631d3e0f7501deb7134084118fb45942c10be0a52bbe03bd6e268108285814a10b60a04c7ca838d539db8ea16a31862e53881a926c10b60b1295beca215cea2985671780c5f92023aa0a5420214c5b28d0b 0x19824e4576ea598f62660210c698ac027fa2680c8a8589b0c6795a708a6c0cc1271a9086705a982064a87a8479310ab844ba3f8480027f284e039f0029494e28faf76073da65b682c000243955540576548f52b569352e8b9633bd4a86dda9ca472920ae17d17318c6ac6a9862ca870b28dcbc9eab5b8e4621602c52c06c1d6c 0xc595805108a5621a4a40d8c828d57f4444ab400b5424ac6013b1cbc03270e4084003c1cd8d8a48211494aa840b106442b800fa0b0d885630aa37e35a2d05d14af261434324897457a9384820ac42020b131036033d90bb0642ce8a056c8174d83e21c1c4af526d68a42c31ae5f526c08950f508f2621344a8c3409c049c44d8 0xb4636cc8ab5d0daa4806b5e184080224fd900d0642ce8a03cc3e21c136ad0043799150b0d450c80f35d82a07b2a65a3c8b05472aabb2a27293519dd36324897457a939056213131036056c817575e1c15ea21ad6f22c033bfa8240196082dce74510d6b79120f500118846121f0433bb2a033a85a6853948e524164e523d4433 0xa9480f29649150cd583a2b1eaf66491a5084b70261551c310351333ed406124b6fa08122c1a8f3a08b30d4e62339e88fd510e6e50102b7d7c68b06a2f4c4c0a48c5614428ebf5322215984259582f161058491ea48289cb490520eac78aca2bb2a15649ae8045d593545544300bc5ac60925f89329f5aa14422ac2e0d0043786 0xaea2a32a21884714590435a3e97c310b2ca8c28864b2d1ea4a2ca4a72007b8b02cca638c7faa8426032282deb308a546fee25b90c6f90c41b02c5273ee5f4480007b2880ef10ee037ee159017d4ee08658490741ad1687dd742218a4e160260b3063546fce449c2c0a11924b311bf003c8956515e9571958a51076caaa18ec9) (l 0xa2b01b171a31d65e88b0c7386c5681e7423ac60a61a1d5e628228e9b20d7ac467a9942595830561552514535a485108964156655de525542af40238acc2a34a218a503526157d4ee08958490741ad013b1cbc02fd296086844a93059833282dfe568df8248c566056022199c5de5bb13ba988a73508559759815ec5725441db3 0x1bec9a94970ac8062a0954985560ec2c88b70210f6a0880a8d44ce9411ca03209463dc1d0c7982e4312cad9541025e88b06a626f3a31b601a3d48f5119d3ad9e699842595830d61755501568f2b36b396898719f10357707511d540b34accaa70fc034a31deb81087b504b5151c1a899d2823140612ea9c00698d28b06a1840 0x156b78b95a35691525510d0250a946b2fa9aaed100fd5216ae264c549d6d449c05316a8001c942a3c1013f795454075a0f421fccd29f6a41c20b6da52152014689da5a5452561e307a23ce274eccc7d9024e2ae690aa3ca646e6e567544e59195e3526944c567951f510cfa5169ef06a51788620b149cfb97d120001e6b28877 0xc2da0770172878750a25a2161e130a493a909a2b05938bd4b7628353114feaaeb88cef02905cae72d204952a58a0b5996821e0a4add6b9944b442b30b09a2b05938bd4b7628353114fea233c78ace2535a715e0528a1ca62052542d57328959852cbc0a7931fe2fbd5cfd01107883b55015714fabeac193ea2f2d247555e9528 0x188b01a5dc085b02060e84925561345f7cd8afc28d6a2cf2614ea0e61e219ef02930a1d0ac5c89fc4f9f998a41019e72f42218be14ce3a42808189557f1458e35a309608684aa93059839282dfe568df9a61345f78e433781407f8f251019f403d4b362bf0b107dd8a0d4c453fa88ce03ec94aa58b65338a0be6b43556612ea4 0x5f389d158766052e04222c2928d44cd12d954642ccc184501fe9b54a05573ea65096662bd2a2a2bc580ce314716e200fb2584a56d94ce0c838443996f0ed566130b6d7dd6172878f029d420a4092a54b05ded660883775c3c14959c2e74e2caeaf02b75a16a792880cfa0220f48b66b5cba38512d10acc2dc883a5bab4219032 0x250d0586c42b1c94a9546fc003d4a33ba6c322e1f0082395412f3193404ef615abb00eec0ad902eb5664ed3a54e54025942e839090332a3a2afc80986572d859913086643c552ceab302bde8d8f241d5f549155355adc6840d2f30213216120a4a3407101544b3b12a2bc0a223c8b06a274c000500e2b0661452872a1eba20a2 0x568d501556151851a09d28e4240cca82486d4a9a9b3ef177212023a908216aa22b26b6d22201622f5240003c5e344a15677288ce392fe401ee5d540839a25089100c9dca8dbe8c323689562058914ea1bca662cd8ad22a4aa6220ad5d82993fad06a3aec362158e4a54aa91ea102c4a1003ce458c07376da46dcac524b50816) (l 0x3003e4a13620689a599960c22328c8f8b004c90e8c5077ea454705d06771126fa8660f3594ed226c44d03bb4f36b332c184465160098562c8662a8f8075e075a3151c0f8f65072332abf15f598143856c9e03a2b3ca6195ca922aa6be30d5758cb8024aa5ad05316310c61d851b06e2b846d1367c88240851748440a15a3314b 0x670502de043559c3b810a05b45c572617c62f433169858815c315145e57115d5568d5a45699525560b2e881b32b6977817e18aa3e0ac53286327ea0901a4f764a0c9d8bc464ddc3044b8c998af47b14d538972a4d8aef992f192b192742899234430918e86253d54d95399607530be180b2c22249b3330224d693ea590841192 0xb994f8a2b0201fc0081162a14ae6151b942a9285a3834a46963f54e9e73f068800994b08a348c2e56b9479a385452505954af6686ad1c1a5234b1faa74f39a23f008a332c83a5a46172a872ae51c2a0b2a951497b3860227c79a8054e1594d66570a226d4194ca17a328e70fd0b543958459b5548fb913b83a851a93eab3f960 0x4010b18ced1290611807e00026487a958c2acf358d46e4044c194ad59f51c1696256a66b87029144349d51c2aeb6009a5cc9085b7109c508e01b940b550892aefab3aa15771c9ca9c7c2080878e242c0cb2c1412d2650e767415654a1292625021610c6543724a57d3289623b9d255c358842b1c412557e0aaaff487d7b790e0 0x53fa8ac0080e78a8003d1055494e20609044226d0365d0e0a097881f19f5088fc83025aab4a270ca7923c8f2c09c1c033a88a73d4af4a8fc84549a5cc90a5b7109c588e01c16104b112d5e1567d538f3890b032cb254a16a547415854a08e2995b27df7e1c621ed032b009088ca80f741bf785c60df8e7322cc6b0aa022ef4db 0x467959f512822ad9628b51b950941822b9184a632145640b033ab3abdd645fb3eb4b152544ee842aa321446010f1d1c2a845fa8579e2f8c4bc2b4b00a3d4acf2b3eb0b2128cb28fc40c635bf0cad91c5561528532ae10be2688b24294701d031f674abc2a096592933f519953295c35839b56152852c953edba883d6de4382e6 0x6e50aa022e0084c0226265d630ab4bd4f359d643088e79267ac243e542c4e849022bcb6a023e5654cb183c06f31c4112e2bd6a6a929d056551d52b9011b02bb32be0eb031e105ba50827088e1c8c1f1e22481c144a0e01c546f542d4fa57bd6a753a14eb575d60c5ac54c2e655108700216855258bcf25380d57c2b0a0b29637 0xda5aa002174df15d5370b18558dc8260113260a045d21f3c000be15c537129c0eb4b1a2568d416094115666945618cacca2c9442df2c01b81db711ad582598cf16ab308133a1ed4049cb7a1f5d3fda20a4a164a2a0e665c0a11cc81107ae010300123294929e16659d056902ba85ed41c718d26582bb1c95a35a58ae2e044b14))
(n (l 0x58869440323c45d954f116e7f7dc5770d5c253516ea4f900c555e743dd13cb770ac132a65ac22cc013a90b4995cb4efc214aaa2d70bd97094d253214b45f4cfadef5028dd1e65a85763cf17c346b0b21283e01047728048657180a3d7c42c8617463b6c12d28166a633d2c1f00823b94021241284d0e6348ae0f91596ea840c8 0x172af8a813b0de84678465a1c5118e1455dc0b44305c2944bfa19a465a311a232679c3a857a8a762bc0a15bb8562137114d552f8860ae16ebe99f590eacc10e51010ea88c313eb100395e68518243293301002d009b940f27d46015860c46013316c8393940f231431464ae68e9665cc65bcb53872a01117e025e02560c53a59 0x45b9fdf721445d954f7255ca53eb84c6accbfa215fd0896f121b15125340572e217c2ed4cbd8009896518175aa60041c47189513588974a27ca3c2820147528bb93e0b76a0286671013f3c83b1a63931894ec5d8aeb5102e944f558438be30a92aa3000204ec65dcee06f4a06d8416588cb69466d460b192d7aa86010728d4be 0x754556245118602565ed5a3321eee1580b8018a45313dcb15a4ccc58c7f5755e8511773628628ac1987434a20191e235ca26eb94a1ecab40f6d42d8a6a0ecf3bbd18fe58abd0aaea814b4389224302c7505059942a4a288d3436872438a14e906441c1144d5fb4e933276682c259a9e28788ce1338e4bc5f4e8accc184573694 0x577e20191ef9a962b442dde8c7f143cb25a40b5bb54ac11916c374d58164a2da1b5513528ab0875210e3728f01e8763f83c8180563f641487052c96902d6e570d03e8a860be3940089121800402e135824e6818a74b2b10d2577e20237f362abaaf42a468ca4cc03239842b020303a02bbf102ea404bcf900c010ce8300cc789 0x80c010aabce8301e8525d55d545563550cb76b2967f122972e39cbeaf9ad10a52a9a2f770ac38ce287813b3b81bd199b19973369980c02b10f2fd8c220a4382c66b1aa9a07d150c17c72819211be008230cc989250c502474b3257346753301002d0b2d9b452a87ea863a68a31719c46da3555755e8514824e6818a74b2b10d2 0x4b25a40e516b791d4ae3e8a860be0048115e2489afe83b1710423728cca3c23358d14ae1a07d14be064846f802142b0daa4ec752c542e3d0aaea814b468a6524c8cc014197b25144698cd1998f1c50e4a93c8838228962af42abaa052d1a2994932064660857c1b98020303a02bbe060086741810fa11b6333e46fdf25d48097 0x26e503ccd4300cd787a7be8eaf449578440a053d112fd05929968a22b298857fe2ff2c94a2e2b9455843a84266233568cd6345b014665041c6e594d41236a94cb770ac5458e3b340e33c4084719405491222b0523257342b011ce14a2215772027efe0301f35a60669c19a1e836ac40a35529959b575a29d4ac146681c671c1) (l 0x25f4b2b55697551d4ad08ff01770ac224e0f6e61584c03a61f751ab7b54239c22154c145dd2802ae1e81c6c6f5b8b3336cda2a14ac52b06810c17cac32b9ea49abfc11866dc64a29945a306ac02bcaaef463fc44be732219893a0a03b0012614600ccb4ba6085c0fd5734054d4a009faee4f9a99b32b0495608c883228688985 0xd69c511bdfb50f866ec2d2bb8a982986acf260b790cd00a01ee002244f200a3fca8929a0728487da865d674181b1a802a087383c259ed6792238ee2a60a3f0c35a71446f7e54ee24e965558d53054854c351136f219a01403dd25500149a93cb11a3b96812649fbbc8028ff2a66a861ca121e4faad4a256a73d86bad6672c8e4 0x14891202807bb04a5e5338e539df6502ae0cd06a99e4cfa84fc5a54c14c352a908eb0ebe818141715fb56bd5b05340670c33f904b22abf6a2d2a60a61ab3c982de433402807b900a2e287cb50cbace83007e0e6330cdf89f5539e96478ad5c83161ae9c3054d03bea38287c43552853825008e7004f1e480ac8e3b8a9828fc30 0xb2b78a93aa30a48ab70b792477ef1502ba701183b2ae476006231165925446240a23bd09f99e30fc33beb50676cb2f8a4a36299d75b6ad02bc1220a674d10b8c6fe2867b3a9db156cd42f79bb560d95522957351485f28144356ae1deb382d669c3054d053018009292c339e3054d006c9295a80ce58f84fcabf0aff2bd8a58a 0x6aa05ff06590144954c75022aa84a152b56d9c9de68734ff2c08a8f1e401403df48698e4c6d570fcb35715c634a90309f96045fc05928d2816dbc8478f215bf1b974827aa9e281403dc8a308bcd0e69fe581151e3c802807be90d31c9b8ae36a99c8d0433fccea242bfaa68b9602f96900c02b86810c17c728010cf4942924ad 0xf518e6d593940438bb5061bd579946a568912ea057c8efb7ea372adcbec00a5748a81c49409ca974240dbaa1e97657b8bf16f5b8c7c5bb5727c168c4b57b8056c88fd82a3f0b43cab00ae86045685236a34a670d1a381563cacb6a9520613f2c08bf80694592a207908f1e42b7e372cc8a9eae904f553c5419c0a01efd9cc2a3 0x2e602662d902474be68cb2a19f4eab28b39a8a6ae178c048ace9a2cb2b8ce62ad206555975143e137ebc8c6adfc534d335f2ce047540b7a545e8964044abd5e880b79eb5e8c7e08bf29282408c14a4d2c18a05ad12a36fc9b502ce71552c548560c324f08f0a058c277a568479a2cf33ce68bdbd52d93468965fe809016d804c 0x5954ff791b7eff2843f78252d47b589d388a4daa22bdac8e2aaa11a8fc4c9574538893a2c515892248181403dd9741f2ae380b0617f51b946252697c05dc2f94ac3687c56435abcd25000bdab94731783211722cd0740a274c410a010b004582eb4818656d851bfcae339a2928502e68dd4ca450aa8eacc04044c9a45100b950) (l 0x968e50083a2e600939a08ff19ef32decc0cc4200ec0cea3caa50b762028e3b14134c5da80a1b93567fb2c77dd15fc59869625d2c258a6a376c4577d1447d9a2f11ee7f7eef463fc10a8607852f8562a18e422b94661409b940f180147bbc11892a9928ac2e5ca004105612d98511ee7f7d0351b642bc5fe632d2004fd33414cf 0x54893da8a319a4a001ca398a711f54b644402ee3251585d54120ec0603b0180ea982d0356fdb440596c120e0e8233a21e476154511665516842ac14b29a81fe319a4a002a451f87aa8de810288b07a8de80a3bfc0903348be32ed3c802939a81ee1905a3b895150c394243c9b52f9593431c539c9407d9b7e68b80412fe2ff20 0x416572153054914c24d2ca5805120e6d0f8a88c94f4405947413ca7983960a533ee40b18fc0260a3aa60b1c368181403de43715caa25599f34bca692800aa16625819c5204cd5dc108a5710c394999490f26d4be5431cd36a063549d3b4fc5448161207f7a371e0d570949b5fc524e858481bb4fbd1b8f06ab84a99aa6ca2303 0xee0903dd9a8a67aa82a051135362504e0a59174f50812b7ea88a3d0f717e2eeba72ed5c9ab3e31ce4b29a8a6b5229a2e69280028936a5f2c8686380412fe9a138a252e0c2654cff85333f6847c9e582960d57214aa206932af6a922cc8a13282eb47282819149e57095c8526d483511859949a4a0007c57285b0e205dc64a279 0x1a0741ebcc006b998f441c935340629d4314e9605dc64ae68560740fc06805ac27793cb072dea982d0303dc62060c01934b296014736c04061077558e83e3817f2e87a2da1508a10fc830da08327a9247e5b002fe13bf08080060a22a20e452c14b05ab7ea44a817b452e8812443aa5d55775630bf29a8a2903df8cf540c0a01 0x138a89925d10bf9932ae11c351c94134b1032b4809352795cd56015c15721526547d524505d68e51d03f01a026520127949b583960d5344616b70d6e8526d483572149e5030e469c78d8167170a687cd2a1c565441882d766686ca479a171a1316c81317784652191099ea38ed03029e9bfca29a81ee692800728683d7629a0b 0xd17a0c466f82af2ac3aace9ff534ec1518c48785832030e565acbd903062d6745b497a3651462d9857d169d5aa144879900b09589baa8aa064cc82dc58157018f018b0e5e68ac35ffc0bd92e0ac52be6b4f299bbb58010d1390ff04c4858cff34559953cd4f1501be24fe95429282d7705745ab0e55fb42b2388532b9d452960 0xeea7aa88402cd024549d2f0ad12630710b14676d0d44ba93ea1f38c388ae42c18b10c1a8e4a332900afaada88910cea92a902ae32b90a4fa8057856893189e95460e668bc4818cd3502809804048445247a29ecb0029a6b9b0941b5e31ff38e34c99e4e1ab3ea1c725143547722df32b2b124e9f55c705ac3e1cc5e146e56e3c) (l 0xa88db168cdab3cb52a8a1f17f8a4a4394d54af231ab6c9f4a1112fcf851c891733cae2a91ea05ed14ba2049111c56952350f93822a494286bbd9255a22ef928f58fc47022f887b0785ceed66c64a2b0593ea502a0707ac22b092a9ea4028913392a68cc4fa892a0135140a01ee09804088645240e2b16b4aa28e01534d8361a9 0x274310b6270a9970dd1272a9332aa6d33d2da81ad6234692768065c9ffa8ab12031442290aa72ab94ae62c4428d448da13f88d1a3b06a851534919fb34b199108a68dc8318004e86216c59fd8351d928aa8f0122faac9a24e550762a0a0c05318e71533dcd75029e9c0ca6c281ee0980439543149da95ca232f7509fc3c18860 0x2afc6300c0d75361413008062c96a0286348ec20066cd0fb2aa20283060a62aeea4319c57e96a350b36287afeab57dac18e04534ec6516d7d38194cf702807b9a433682a140596c4ed6d2233a20341d0b91d85514c59b545a14ca4008d528d61658496155050362a64a657295cc57414a3522d5ca52894d1fa1075088c418c00 0x9951274b14d2d8bc1b8a4cf9aea6c28260100201da555530908a42a9a571caae62946a067cdc7b9c71d476565012694d756bea8246214903f8738020c3b207104e8d2830754e2bb3454d1272c9a4f300371499f35d4d8504c020133748349698b123e02e66414122eeb7c26e3d9d56795fa5143d86596566653cb10a4ba2406e 0x955b94ae5ab98b15a7416f0534c6183ca3522d7f004e80d3a5439aad2a29944958f6f34be1e76a46ce2249d1977ca03466adcd4529962b4e828187234e248c23eff0515f8f0a3cab85867b3a9dca572d54c192b7aa7085329c5a54a3eca253d9d18f41905a831d9b841e154c274a532c569d054b153759d1548f668a9d1aa499 0x14c148a50a8c4731532c1a85cb17fa26d93e94226d38a6532ba0a96283ea3a07e03424da448f91a4410496d0220e81f84102b66e3e02c4ef9994405b0c20eea1f8da22b5499793b1d4a034e62e8bfa8b6b092a064928c6b57dac84d4a3526d4cf7125ea10532c2cb0a2c2ab6629a6f6881e14d358d339065f2885514d14cac02 0xa4cab00ff452aae8522942a81c2ab09aa288d3d8a37d2035e8b9c7a53955cb54ed6fe2c053069ddce00d986555809ba9aee522944a7b3b3403dcd8504d3e5ba97d2035e8b9c7a53955cb5e9024dd7500d593e52952c02914a252855e61ecfd3026414394a8a15126e39540d584998314bba95cacaabf4a287d34c18292c24bb8 0xf9350634fe52765c3c24a392834e69a12062317aaf2601bb442b38528d483802172e54d25f8ed047cbfc26c51eb6680be2188485d29a0860162a38a051498e08ce566954559056fb4d224c95987402d1652c602ceaea4f900c555e742d14b3020e23864a994d1766167d54c8f4a3c2b96ae62942bf981b7135f16264806ac9da) (l 0xb380c03286a253d62e57ea4c15c47d014a0004621415560580d353596125a04cd66f543047a9a09fd61c55614ae168a38a051498e0a121a2b2f28eab1128fd602250ca32d449435b8b310053dfa08c552b79c0f312761e1c49f9f37e2bd15b4723140df8c401bb014f442bf46708b5093b0f0f0928e4a8efb34bf418832d118a 0x457f2fd0ac17350915ffa50050a32b9713484c4cc50d2843fe72485351619548c52f83e2a180080186d18cb499acb762eac18f540e6a18587940a9973521350e95d53234e91e7c7062be084a580a24aa4754e140f76616c221d40e1872549e44691055b9834d4d75355d9826ea6528711ee8b95329a91238c127fea6a894745e 0x61092004f0158881d103aac6a3f11c08be1c214156a562abfe59d16b12ac4ea51ac48aa81dd53010100c45c95b535264e544a7abb55a0a52968a402bacacf2630382d40102f147140a2936795a05365472d5a8ee93a51c1006ce382010396010071d11281fe6821994ae00404fd6b442b06851a8f6441409ca807a2048dfd68d 0x64d7cdaaa5709897f91d459a7a9b81592200d51a2cf2615e6579d4bf500b468f55ecd12d9f51d14d4f9df54e801fd14bb30a3ba14039ab9ca0d5de5bdd4e2e080e4a77aaa46814f30b943a8e2a2815f52ed488536b3536a09174aeeabc6a57a938a010d0360aa629a9743df032ae6071c3f04a98aa51557ba9b40a8912508806 0x3dcae0045214ca505038a1c1095f3380c548a0641e11225a50103c20396aad40e3a3156a12e460618b7e2037e3416745a540c1140203c08a52916a25a62984c6e23a90a3d162050e052f8860a3503dcd015c8a9402304ce467b8cfe35717fddc2b10f289a9561aaf1aab486e33cdeb372ce0b3a29aa7095b4628000957554b09 0xa35039e3451a4b64a778301234c9c043a14eb548c705356073c300140f4a0cb3508148c544c2daa860d015c008a95bd69450636683cb4a3c289155ac62b18234d148a06ed10ad483813f7128e3397f81a4b9c06019cb9d1695031a6008530711ed00f4a114d59962050e05109e8a94be2181e051a81ee68002306d606468c633 0x25a51e11a02b9152804609abb2a9ee329ab7033e617770ce4561c8533dcf450d4e36fc67f1ab8796438bfdc67a5d40d5560235d9113a0a0a4540a51caa4ac62aa4280603a9c49c52f857002204600042b9a103962ffa5d05c1d555353a94ea2debfc04b19138228148c54ce55614d0491bfd6440d15082f85722a5008992bd4 0x95bd69453586fe1a93380141e9682b643c3c62aaf2abeb120d341934a0c0aeb96967651e03c24306822a5008c16d55b75143f32cd5f803b597b281d3346d1a8c745ac35d78a67b921e65280405057071438212be67018a9140c83c00401cb0fc915540552f66004b3b504488ad631580d47a2e562050e052f8860a3503dda843) (l 0x1a96aa59ac5cad1b88e190a758b16bacfa3509965181192c01343ee60d3491b1858d4354cf267d427e46abc6a88f896b3fbef1296aa61359668bdf2555e740203814dd9a4aa73b4cae239ecaa66c9f72a91e2a81814f4e2053c95a3500c0e9a8b503dc6333dec6548d321ac733ab41ab0508143a1631516d0985b54d015c0086 0xd67453bebacb875897025107b38a096b62a90399c40bc133e4d601a88658113df90915ff4b901d7104a472ac0a642c056fc00d6121acf2bae298a68c057895e350013d2a5aa944aaa7b3ab38a826d4a9e2ae23a06053d38814f2503dd6d5a516be4da0a85d8a4b2244b4b1301e32ca3f20d5d6006322b3a04e8b545fc084eaad 0xb962f558d4d6f9230b4624ad01513d03212d59aaf318068228bd1c45b149616044c230e10915ff4895dc12de8cf9a32ca30183030918609635c1101db06e96a1448752815e757a54b25ca9adb6069a94a76e0a2d5aa2a182328226cd6b80eb88e50301f20c420acbace8a778c66420c119411366b4c075c4728180f906210565 0x58ad69d44804b987e54917c84b044c185dd41cb64a69558c11aaf1abc4a88f96aa6bcce239f43d94732a91e2a818146994f2504c6303de755b58d1a8f28f45241e8b51ab87959333ddb41aef1aeb236a595001e3c6b9c0a012edc028c15411eaa28fc35c6117d132a0610965661187057ff63078cb2904c052d14bd58c162c58 0x289c40a91a6957daebc503de1c439200825dc7b22b9a1a4695f7a7d345e6821cd6a82f915ac62b732df6998245ec55754c01f4265e20503dc02454a99d2823ecd17843e891e06bdd3aadac03a668d46348d435d78ad2acb4a3c219dc0f180e78d14d427783006209a80b3800efa29548970424aab289898110725aaea88b962d 0x3d6f298004bd81b4079c393014a85d51182c5ab15a966a5a2942a0022f07b29f4809951e858304b2c1caa9f8a8aff5ec1f04480e20c296c566d6782bfe30ecaf52c16c9478aa06050f2503dcd146928c014adaa099e8b632920ed4a8e6b5417c8ad6315b9940a9a2d5b9f8cd7f878753f692a35f68c92449a59f54be454a0113 0x503dc0335003aadeb4a2864f4590c755241d55511978a84fd1230c76b79d4427a295c008cd289831ede52ae840f7b5a108f7917fe4c3a8752bd8aac0e85848b7a8148c556d5850011b952b90e21c900412ee3d915cd0d2350f29b6eafb946a6c1c68a7783006209897f4e0355280a110d819060a8aff48321591501c93c15ff0 0x60bd57995435719def500d485a214395ac16ba52b80110203ad28af12a411a6e3f0ae0e8008713ca068950b8682a7d345f56a8668b51803133dcd87815d887b03e64b13686c82a246d474750130e591562504980b182c5ab7aa60b25d40c1b0357a14d8596454bd5d0c0d4145ab581566500844f1540c0a1467929a28600a6c6) (l 0x540d64512148445feb02acca6a1a0528c75511162856d304c0fb906f3c97de46df8fc1810e886bb68956262cc378e4b2a182a602d27910544f4adfe8a0424a50ab262aa2802a23054b3182a9ab8220dd110aa8144579d5e95c0d1656ae0a206a8a81ee4140ec85050b2602cc6f4ab2ca502b46aa8a934eac2b3ab17f842f6965 0x7004e6232449abc8af2abd42dd44c9a1ff020918a4a4d402263d19b50ad2a8101c05b2bc8acfa920a91ffc69911cacfa0d545bef1abc8ab22968b43ab40a837b464c2aa0b81abd0a07ecb22a5eae860696ae0a20607dc10fdbc3c02d660a8aa92c41105443a3a82c8a602956a261d182c58b16a81fec57a18c02d55e35505630 0xa6980df127ee338a4a439dd54ac4bf47151e524c67f391dd4a111063d4a00a691d416d53195f157b949f526d5a251f94d4522b61aa0c23800a7ad7034b8993215f152a14465e2a13f57151230c76b7b94b2d0a89831ede56281ef6b42100729457350c81c145560b92961451eb4708778fc40d304492bccaf3ad2c79956552d9 0x611312de362668178c118a258c972328919cc7594b16a55b1506f758001c7312460e8538320c1369e265c8319a262b02510781aa042a90399c41b9f5d95a656cd5f0530c0369d783a7951dff4e2a56c55795711c5340020e011aeeb5d67d226340a3951879b5aa31b62a0199eeaff9f6a050fc500963a81ee09920f17fd45c50 0x2a02f061adaab82a0df19b066aaea45a8a103048a8f48ab52b16283e2af9a994a0022f055aa0cd486c6c1ba1e925c93e57c54d0daa4d8b8014227abaa970db7c014cad23a5156a01db094f2daa55295eb141f357d14ca51c55e6076c5e168154a00a5b5506132eaeaa5c3ccdb75c1506f69d40bda82f3dad18aa9f8070026f9c 0x2184287fdb457055bb568d53f18d775370dc286503b455bf557fdc350080997ab3f0d8f9b45e44955520a3c3b70460744fea3a04457c9b403c93d626294aa5287c8a9250a1aef64956c174aa0316b00817aa5f2b47ac1a052fd553f2397a16ad1e4491a6540c3258aa3beaff884ca531d63a58d963858e54bc0008fa265234c9 0x7c112038830a69567817cabbac009ad56f9421ed54016033e9316a5a899b71040179c110b4eaf2025ccd94b94704b07b560c4070c2b5ea398e5ad518d765699499754fcfb53f14020f2ac75241c4bd842cd9393f7418d2aa629133c9e6d8aa3ae050d919b0503dd5ff48d4505a8b029a8a0a30a36ca21c4899145844c9c8180 0x147c96026547c960c430a5df940b19a7a0a9f97aaf6ac067da8f28fc502807b8260100246cad0e266d6d6099f4c5d36ada2b6eaddab86b0f28a1e79a315254962ea65835aaa52b65064df09244c08822181510f6079d6b0b25a10211e517aa5fa82681c70b1bade0a062c92a4c0dcab36b6b1b31321e55dd5b450086e10209fb) (l 0x22a5130cc5f500052dcab62a0c28994a617c94d9b8a0510b8cd0feaa9f9f6a050d42f2a019e4fc500963a920e5a2fd5cfc36666d1791255ea0b72964ca55b11d2c6ea3fad3ca07f84411534a94a9a29c099a86b133e088d90745ac365e03fe3294bd540e3a58e1637510956a0022f08029f4dd19339c0029fc20c668268c652c 0xa8a809254f96283e2bc731c71882868ed52b02ab6a5fbee0510500da7241cda18d9f88c140bc865aaa4ca58e9636503fc1263abe0aa6ad88b492ac4ae33b4eb17f807802886a01a3856281c4b2dbab86a4d200821826269c4b286d794bccbc01a77e004063f7ca1586d264bca76784a3e156d5579499730d4d9d876dad8ab82d 0x905080991f8acd1c80fc4180e02771d0472895dcc38465a994a452b0a9f352810e2b76a55a97aa69d88ae3397ea51bdaaa5ab0c7c555f55b94da38f6f7b0421aa55c16042d42ad54e58a0f9a996ab52044505c15605c28500da710f1c60884d595756681ba5a8a809252ad54e52b153e58a0f8abe6a65ae08b1c2aea26ac1ba5 0xacd12f43922894af51ed70d54f950e57c95f4536966b7ccb503f64512b4a26bc97a1c9298a512a7ca872be4ab72a288f03f88d1738828d23a8235e8a23c1051fc468ba87385b957e61aab57ee05103fa9f8a6d3920f6f0f00b5fd5cfcbc9d416e532d4b555b11d2c6cb1ba8fea07f8056a55c15aa5ca9050604268df41fc26a8 0xaa92ac5cb16ab42a130b450405628748882315c09b7145996a887af6b7e2185ae561a533961951685aac2aa91ac58af509c5490d82872882cb05040b9a95aa3618540a2145a71aa33156640422a454a0200c09b3098f5fc89a5040b8aa11e920394416602a26ab92ac4b860724a62944a872be4ab7293484345101fb09af2b4 0x2ead32c0693341c236a620c0681058da78103813528e475faa95afca1f15f557fd364ab2a442eaac0a72978abaa988abba99aac0298584c49962f534ef1586540cf8595fac677719ebc52e161858bfe1d51ab78e55534561c533961b531961a51881c2a144dd8504d43d95a65529ac952008aed4d970b90e29a0b0da978b0c29 0x304df924072882c9a7778910b1518296eab70325d2a3050105a28f08960a44e196e064ba5460a020b458984b1a752c561480c0103590cc01026fd7f24906d7c1ca20b711c9a75afd8155e140cf5fd57e510aeea932d602eb8bd53f5855519536b63c95801dd6364bf2d3cab3a9b572d3e1b25436d1ab48a9fac04b17abd68262 0x9503fb19163acd0a601222d4a5a28f0926577917aa7eb0aaa32a093116a2ebc52f56195719d1246a84e381f5d68114fd61554655a3559962f55701303f78f376996ae41c1c461922c0ab32e169c3f539418530b09917a9a6421755033ef1516833badc1304b00c072808388e1900406418348ac8569944e1853852030040d643))
(n (l 0x4caef22f54fd6155465418568d60558bd5eb4130457a2c586236ce648a96d6652ed54e50617232e5619552b075d1a501a04260885d19207090605cb176aa72c140052ac5c542624cb698066a010784ff44d418560166a5d020c2e6465eaaeab0422acf0704c32ab5f8cee9a23d91b630087306b2c0116151dc6ea30569954e54 0x3a563536b6bd619533d61c5b095a4556944b5009a4b0ea8e41226e8040208e126e8a2ca552dd4757891642b4cad525911c20489ba28b8c14040204dd1c02dd4489afe4c0a8eae0679d4042e69134cb182ab6b5d236d6ba5088f162a15920de426a6b230d62c402a61a6cd8adf8b0b297ab0ca90cabfaad3ebf2df800ad2ab52a 0x1a800e1a578e575b0969b52ed402642c38b0daaeead9a9aeb2a66c54150013c7789189cf168a5b298cb5165da804c8587161b5719ec355afd5b569544c5049a6b0eac3ca41210b1cd86ba00b67806dcc652924c3586d6cc5b0541ade395943c1a1ff0788a22790504e5820f36dea718726152d0b09a5ca6956af33550061aade 0x5334b13ac0d19ab75e94a43e4b142b8ca89fe6057b9d66f4ab7eabc2abfe0961d6a5576557e581d600535d55b54315825370d929b877e45e54dc1b4608433fcb4129b7f372eacaa76af029b092a42e9ef522b3fd6a25b25410f90d59b94785121005f83394d759b0dbd9e01b771a8a086d0479250013c1396083f0d40d7352e8 0xb459064450cd4e056d40a218a01c8d55b59c005047390c53c912c76508de61afca672b02a837a1ab1ca90d6405bfd70759814dc78f7f8bd547534b66e2c117172c54a088c89789c3e12b4b22a8a424c8e3f8ab8303c2942aa68b8716a45ccf1021f754395dad7b5b295ff52e156e5c28832ad6a970024d1824946cb4cb50b329 0xc0736b5694670bb91b9f490be80fc449abca6823159914061487fd6475905633553173847487873736d788a31009897134a9d5c64afa1fa565541c228372e2b15ea134968d5a50c27f7415c056b12104b5610953f0307e0524faae728dc81c2283726d70060184b46ad39009fc084feaa19a2efbacc62c2b35a255fd515f794a 0x4b50dd1bf2e36510cde0940312d1ab413feb80202c122008b0d7a30ccc435a83a48a01c61e90a210a36232d254315402620c556697e81e116a2294a10c496a147c94a7e254f660350188b70062c3268152f80568d5a09446f0615bad68b852d06b352822b1f887d500bd001c1dea09044ed1946a893b51554857412e14ef0c83 0xae64963d449fc9ab252c90b352c78954fc413fbe8ba8260123955454d978d14111912f8951b7f88ac98a27239584a839e95ac8647b904677449ba745c5dd4ee5bfd41c09d30237298ad02895b04665a87728386c5465f24d2e54ca592c6081940e0cc0554207f5702022f447f9a319e5e520a791fc511bc1c3a8baf23b5d5037) (l 0xeffc83dad1856a52d5d05b2a4d7cb82c188343539de358395c573cd2619826263531cb13ce04bd1c584161158495915b4d925a996b95365ce2582d5685ac96fb56516a305181c15411f1aa835a509394335381655031ac0706256558c97523be80c464a278c05ed4172bbc7ad1b513be11bc0812c4089db65aa596d1b90af113 0x1412fc08de07c427bcb12f2d5e5549443b30e31ae46d2001f9e22893f369d8958395f6508dcc561555ffeb04d098508d428573951bfe78198b4b6411406c13d63657a80a158848f2eb0df14a07c24838173557556459296cd57395281d004bd82125800b894381b8705403477cc2c5aafab0a2a20a6212a296a1b05e125b2880 0x60d85e23f51f281d026935480a18d132e27dc091c090cb804f985354e14a118095626b02c4aaf6a6b2ae6aaeac90aa92c98b252d94a097876b0e5aeaa0aaf6ab522e61481021e78000f329b4e970d28d0b2581d608511019a07892047e0f921164504769286bae0aa6af8fc03fd32dd60c694a088359573557564a574d635596 0x2b072ad2a553ae2ab52d64a19b8ae7961d4ab4fe28b1c4c2dcab6ac9ab082c22b092d6ca3dedf37acd6fb56495945ae56a359574e60e91754900400c1a00e51059b448d02c5ad6018c023c4036496395c413fbf1e2553e6a592964d554563d449f89c8e5612a0e7d4ca5d66cbad4011282a2f150418a62aaf6a590cd14624049 0x4b30b53ab54bc06472aa92c9aa0978c582647bd70ad1ba627ec837d76af5abd8a67bd4ca6cb9bab232af6abdcb21c86a410d3645be0eb232828c0c4a8dbf93144e612ac5ad6032945d51aac355a70a21455ed5105310950f45180216e931ab52d4360bc24b65101dff907b5a30ad4a5aba0b6549af9705831068721a9cef1ab1 0x8ea4938677fa990a3970929886b5074914038c3d21443146c465a4a864acdeb0fa5354115849d8227041b0f1cfc508bd00f74089da329251276a52a9aae825c29de0e062190dd78780e6416d929a2fa80c8540dc01cda0b48a924f02a88de190042dc32144c168af5004026b1451d281812996a81072164a5473c9a4b46ad286 0x45294263e09c9ea147a1cb0ba00f3154c9c9314943aa3be8407cd9eff872d0ca3ab990b082c22b092d92a19daba4544c2785b88104d628a3a503025008494b85acb43401ca368a97864010b914c72b682aa4b26a825f5812a214325478504a6428e5c24ac82561b68cac6e46f04a0180612d1ab4e4287509ff5c010160910045 0x473fae0f45e0261805b156c750ce0550151f80511cad08ab6aaf04a9010c848829aaeb6a996a405d9fd099204e4f50a3d9a462222458a992a79b5a91461e8c40d88cb40e0ddb90a218a60a992ad3a3c94432e0fc50aa96a030260f2502059b88e0e04c01018c72a3c027f0c868b8c58f5b37661e9d9f64c4192acd2fd03c22d4) (l 0xc6b072ad2a553ae2ab52d64a19b2de095c6f0d0829ecef1ac1cbf916952ab7fd605511bf46666acbbd24a8408829aaa5aa54361025342e8ab401adcac3ad6ca2619452eb41bff20f69b1578d746524b072a96a6c285d68695072cddf8dddad3130ca291ef432d22b26ac24a093cc8ab24a27fcce12a2143254884b8a094080f0 0x6e989fb20df5da831b303dec53cc4bd99eea978c599bb10cae1b8c45127f0a2c1cb6d2c55502a2f088296bd80ca0272e1bc0a03424d0c7cf4a8bc2c5581563953f1e800540a132508ab6aaf08e54fc508bd80ca0272e1bc0a03424d0d5ff4203ab990b5c2b40968582d4ae56c56931ab178496ca203bff20f68ad44d7e86a73b 0x95f656b9046281cd31855721d915ff79958ad8b5c5920df48a8d8319703268e3053262b16ac62b90549412f2cc58286f62f545a9140331b102a89d3023729aad0a895b04665a877a8386c94931d5c22632e147fd6234983d6ceaa58070ec2b589c63eca1c15ff7d15a45a4546c18cb819347182954964c504bcb3160a1b3ca4d 0x954158a0b53aa06636205500844c65c28c81af58d204be3f0fb2b1c589da30240aa19b783f08418e3a6a0e044f3294c28260e5b3036a718f4ab5c82313fe715eb850ed362b9e0da7c39492b40ad0aa82a08dcc4a825b18aa41c5c5a9851626328440a0b630938f640b11d351f1002e6157940dde2ea30030af2d89568d5a4583 0xd334963f51c0ccab30b272ab0b26aca0b29a825f562e1ab262ae6e2514a2ab0712a188b690bc220a7aae0a59cc60623450204b00b18d1fc4d4a447c37164c57a9fd65aaf1826802a3f0841e757454140380086e8507a3b48a35e75c0512e1b05190eae39509fe055a454c851900a1b04295494c8504bd22316ac62986118bc67 0x806c84a0a1f1159bcf5f6ac1a2a0286c6f2c30f868142e0784b16b50a0077dac023f03025008388f543920084714338e20d08701e12c7d0c3ac6d36290e32c142633b60561f118174af502801df6b087fc40f7d1b00de396b5ccc2374e1388e212386e2290e728cc8f5733500d08f479441f381552fbd55c576816d85241c9ad 0xaa920f382e3c96b537b68810f44312aa8985b82961901338640080c86f5d482347cde98b3fce116a5ad733a5138280c2917ea88de23ed62d2219cba82e0010010061ea39ca5d2e66a847934018d5a160a19a0381552f258870ce5c6d148a4109de023b64c665a2301904c63c8a44e0b8ea5ad56e0263482ae00a230680784b00 0x2c0238616b5554bec1533debe517f687fa72a5639cac81d336d3f4ac8ab30b0c28b2803915721431799caba2c3a8de5b456bc51f3683bde4a837c92a715a7ef654014513842e0ae408934856e03a6e728e705a89cb1f4757b2004d62606f7cbe0db522ac1ab072a728dd55411e501019d90afd2806233c75824f340a902de2b7) (l 0xb53ad46a237c90b0b2d9eacea98814566b507481c224a3624a867acaaa5168565451e0cfabfca68bdf6b05ac84a913505c0a5d49273394080e03814db4c806e4ac0210029bc375220f8f2c84a6ea968e4027f32b4e54ac64190a18bcdb522a82024c66211e0225a038559608578963c4277d36a31669340aa3df6a237bf4b1d6 0xd731e8bc04c30cb65ad9aa0a00547c2a24a0e051b914514764b3c7043d014026b9aaf0675451b9ad48a28d89bc2bff3b2c7ea62027f4c0112dd4cf5145e127e2d56d06448eaf69d0a33674aa0bf867e29f6b2aa945a1595147833eaff2967e980137a555145e3e14fb54b50181305aa810a6059b88f4badf6a68ba1014849c16 0x8ad1d078aa8516875049106f08a2b78049f4a3021a4a4608892d7ea6abc28a9dac55530b1d505fa607fac344ed1348a89d23f550a22ca982bf504e6713ec754515bc1d584fe015e165a86705a8285cd4054de114542049d4ea3ab99cb242cd6b0b2c30acbab30b692a2cb0712a18833d4fb5b214884b8a2140829de3c2a35473 0x29812b91650495a9705aa5739565dc88388ea8ac25827f42483600131be74848fa5c891d5e9803c428fcfb25c164259123abd2d41b013d8df1ac55661cc402770d863d516579084ab78f803e7e8c7a56145fc8b7a955c0ab05a854f4c2a10220a9aaa2a6c24a8de115511be79563544c490b0b2c30acba824f330b5a2806e9ae 0x6492340f8a781a2a4557252556965053b5591595153c5ff11a718eb08c0281c8b118a1336298748c0df583e0a548268477d9603c1486c71068438f1044070945559593d6c25ac95e95fc8c7ac28a09fcb7a813b1cbda0508aadea095d0a28245e672acbb910127f461b092a0253027f2188c40246c3269165355c3c4d0284541 0xac955a1d0230e8021401e1be87d5b191c688d1a86829157278596165657ca608c25e30732ba50d80a1c0779e2ac9640b8ac61244e08a3696468bd50d88d1ee5038d72b5eb0ca9e700a846ebaa4c84d61259f1459408a7f94ee537de0d8040d0d1fa50506148e461d7c602948396a902a48aec29dcb8521759284d0de4461a678 0x937cc83e13490d028f115ab2af02ae4b6ab1a826ed5197d7653b80a7c3ea68877014d9765ab83fa911357e1a086f9655a26c61a01e12c9655c4f30e2349694acf545acee029702937cc83e13490d028f357e4564c01e250a3ead8da20500d157333a1165a558965859b92baad4aff500dd8b0990d58c1488f86fcc0a2cab28fc 0x951b7f932cc2a2723958f2839ea02c8647bba46775afe62293c2f21f589d52ca4415f54c1f01a8110a596987ec8995c47eb83d2245060b92e4a85e1bff6b816b3b8c8256634852587f4d5fd8c8dfda0855815b85a482c0c3197f2441ff9bf77c0ec871a21ed12d36a19b907b14de5b6b5e961d58354f4555553d5ea2ae029702) (l 0x812f4c5625589962756996d369d6bb5b394d973dd62055f56c75c415a95a8c1400ab82a823e4a506b4a131a866a702f4a063580e001957a591d7523be80c48ea278c05ed4172bbc7ad30513be11bc0812c9489db684a596d1bbab9913ae69d63d449fcc4b2facbab3fac78954fc413fbe9628260124e55994d979254111912f8 0x78559a557ffac1342b543850f55e3546ff9e06637ad904501b04f58d95ea03d562123cbac37c5281f0920e062157255e565f5b895e354a074012f608496002f750e06e1d6500d1df84b40ac92c52a92a9884a8b0286c178496ca203bff20f6b4615a9605741772935f2e0b0620d0d4e77e16235715e434986609898d4c72c4f3 0xcac829d6ac42ae4b2eaaceb30acbeb6fa825e1dac39762aacac82ad48b9852040879e0003f6a6d3a5c88a3431d61c587544406681e24811f83e4845e5411da4a1d8b8d29abe3f00ff4cb75831a528220eb5621572597d5e8592966d504bf023781f109ef2c4bcb5cd567510ecc38c6b91b48007e788a24fcda7679623582d423 0x6f9bd90b882b4ead4ad9cb51af4ba73074962a48020060d0072882cda247296816b00c60133201b4eb272e209fdf8f12a9f3facbeb312accb1ea24fc4e472b1e5073ebb52eb365d6a0089565178a822153695905808668a312024b06c2f11fa8f940e81349aa4050c6899713ee048e04865c027cc29aa70a508c04ab13402ab3 0xacc2b302c52a0979c6f15c3154309e38b2da82801562546dfcc2a2731e56816b01bea2ea8d561aad385114ab20a92a9884a884a8c010b7498d5ac0a1b05e125b2880effc83dad1856a5815d05dca4d7cb82c18834390d4e77e159e588d57e52a9d8655fd6c750cdc5790b38a55a7f1458e2618356096625895626589d6cb51ef 0xf4ad401f981db01ae9e2d0230296d11a505e95c95348880e139abfe81ac48873b6035d3c2f101a719508c14034e66ebace600f8009bc57754661b6ba12a11ed52c8a815196806e852b956748926bd28a531a7b93167f5c9d4061488696b3511bee75af165c53bd49add3b414704bea67baa5f2ea9c03636a483c9ca7d29eeab3 0x5224c512b36d4ed55a7e731d5d08facd6e75af165c53bd65f59804b0b358b3850d85a1303b6035d3c2edc8c208980296942a81e68e7a5aa14052fadc12c0d90282cf12206b9221ced923206ba794e1680d8230e1bf24b20c1a4b5450d8e040f08ad2d512814358018128207810711c7dd8a59d0aa079a080d0871e2070ccd5f 0x6b932698b412802a7050ccd79530d258a6f09884a11c870d52c92acea9488f8237906cf2b40b303b6035d3c5a0460154296c29acbd2a3014ce258f105319e0514110d52abfe81abc9db1b354f0bc2d02305001540a2dd621949e2ff88d21c74600f0f257c95665728500d1451e2088b0173357fdb2431bb2aebab54a00f89487) (l 0x883b96895ccd5ffb4d61a5007d2b505460dd48a852b95675a0bd28a53494a69ee7f5c9d5a650185223e1263abd98b1a29e786b408c02ab27cb264bbab4c7889431241f2c3593a379099b8d09f2c991c0b34cacc920f80d04739d8a2215ffc8d48e8981241f0701c397b7cb4961a0c357333a2544c400f906fc291c038330105a 0x60166b16360e14b426076c06ba785db91891176838266c06517a514ce258f112802b307c381e9210a7727c81e2c5d665728f89801a08e70f3629cc816220381dcb69aabfe96a85014beb704b03640a0b3c4881ae48873b648c81ae9e5385a03608c386e0a4d2503e1348a994264b055e3280f12d57c95664907c0500d1451e20 0x307310e556b43950f5144e74172048c7a64dd5477d54d870a4524eb04a8008db57055b956f15d333dcf7588157d57756dac734c152f5af14907c2947578a5508f36d46c340ab401400c72029fcd82718570280a7b5b8050bd28c84ad5aa54b572940a17a5c15411f3fa9488f92e288dfa80db53836488d02b42a61846705c4b2 0xa557fcfa588d565536963392559d569894282b76144b8de2e54933759e322686f256b8688729344ed192a708c86aa1cb0ca6b54e0f91a438f177967ed9209fcec56b5454191a178b0e2a4ead926e541c192ba9875538fd8c28b812883d130e17ba8fdbc812bff210fa559562359c164c536d72355a7e32d6a8a832342f14c95e 0x5ab8c08c0378559a557fce368161c50f16871cec5e2b197d6289ee7fd70a2c16b0e2ec59a53b5506fb3036a7187d2e1488d4dd512b36d6bc55a7de358516231eb6c952c0387b55ac4e320b5b4170a412a6dab72ae99e625ece13912fb156c6533dc43370ce2a50a0178512e1349299524fd1d8b0ead2c6715b9585160b544d9 0xaf846904ac84b1f4757826b2f84e53e404f670bc70ac873b6cadcab78a1b1dd574f04541bd2f533de8657e14f753257030387d2c40b2a2c38b0eac46a0afcb3b8cc36d52b55a7ed35040483e78c39172a752ab05765896195f80cea9b4b021fb595959e504b637d4832c9d8b0ea98ead96c11e558c1f98f5b3cbb9b72b11a9e7 0x210e56f161a0cbefb203769a14821689a028317cb2a4c8a0d886ac32813db014291d0a3828326702ab78b21286897a8cbeaaec0218d8f6e5ec82b6a4904a0e0a194a32a2c38b0eaa71f1028703a13d1281c333aca01e46b0d2a56a8ef8c874da3a0d714c831849138228da591a0d863ab70adcaa3482d526145394eeac12adca 0x549d5338155b956f164250d12f5197c9a17ca4a58c91d2c46e1444416aaffdf5d12b91aa56a00f9d0a6d2d8cfcb38762f5cf753176b5303881622bea86cc414e1ba220b1c6a6c005f96c812754ccdb4dcab78ad9ada8a97a8cbe49a1941619bff80d06595144dda58f0eaa56a9c7b4c49885a43949a58c849039b3c5436620b4) (l 0xa23002a87c5dd71240aad93a3792c4388e2cfcec5111932acd034ebc8d55ff6e54fa5150e21be5259594f7588162155407dad8c388654191a1ff608a38d71c5405fa38921ea93a90de4d094d854e13f9e4a5f2238b57afaa1b312538230c8280c73c3e0a1c5ff81de41c4149a21aa5f2147e435619409ec70fd15f82cb2648f3 0x126d3001fcb1104549b3c61c178ab2c5c9253689c5fc4145478545a2289a82c72d4059e825628372ad9a8cbe6d2bf6a6fa9c4f17ce360832ce309901b48184071314dc2c46a4982d42378555ff41965458694101269c78b0191419265452c9c4b0cc36d569f78d4b305a9b6adcaba679897bb156c6533dd26081b10cdc60ab95 0xb0e2c3aa9c7a7683825000cd5ddaca8efa5aa19c34b69aea024d2f58a56cb5241ecc5e0b44bead503989a95972c5cb1104549b3c61c178ab2c5c9253689c5fc4145478545a2289a82c72d4059e825628372ad9a8cbe6d2c087ed412d8df51b041964505b194c817350611b496201c6e162353b1444416b6602378555ff869410 0xe32b4461682b5c12ab110e54ed0880e0affc1c3e9652595949a14283824ea9da38921caa832d4ad687ac12b421336e55bc526144a803f2421536152e49d4e2f9b24716cd47e2a8d4dab5b20825556db72ae0aa74a4a4832a20b2a282d300ff0e2daca9c7d084395bc58684c15b54112422495431f4f904e4715c4c0e299484a8 0xa715d7ae0e1671a4c834ae0b5ed11516219411036a57fd732cd041dead9a8bc8a0ab2c92854f80c41c3714b298a2b506c3280b5caf7825f0a9b35e990416a6da6e55b351b50cbede15fffeb41961c5b69538fcb16320e6a18b048914a803f0d2a100153cca0a152596f08418e3d0aff2abfe0e2324a2b08a9275328eae798866 0x2a58b822ba6e7597d65c59754f85241cf653dd4e3196759816625c6d65b504bde258915e27b2b8c98157a577d09431801e9482a461ea6495a05430681ca3c6645008d3ac9cb3facc4b1ea24fc4e1b2eb32e3cb63a940a0e3bc4a33b94659838e32565cb156a2aca2a8c2f03665a816d950fcb90c5f24a8a0dcab66a32fc22a9d 0xb7cbd2a04788298cf009a21a8ca50b3e1f5378b902b44188681a93c4021eccce4400fce63ab8345e943e02b32f89a265089048892d538d6cb5252a48465797ab3574253b5432214ad4040fc9020a6b6c038ce05365e97335e54629c29cce443abbd8800dc75cbca6cbb44d8c3403c258e279be88e354a29ac061ad4a6e5e2a97 0x88aa7011f78a9c0a0c1a056855c83c456557954f502fb0f8bd282b337aadf28cbe0a7cd13284fd72224b55415cb5252a48597ab3574253b55595f50f117954f502fb38f638ee9801f1e200332f4a196f54e399be5053e68877014d97a5ab83fa911357e1a086f197ce37a135a5c9837cb49621a25401f07b61212b518b60b8c0) (l 0x39033798a155e4715ec4dcab78a32f9dea8e2aafb8315ec42a5cdcab78a652c38b0eaa71e2724354555b314a0243d472066cdc4d7ac759b2ee92ba0b2133047bac40ab2ab1828157d59c964d58555305b6b1cc757060972a5eb802e38b2dae46a483d38b5329a0489902828a4f594141343d0e3f86407aa5a074a855b95401f6 0x47950f56d486f4b54e4581758c30d90483d94f85949654595544018173a1a0ab7080759c8d850d8d02390e89d2fab4d743ac3cb1029c83087e7bae3e81359f22f84e5027be3104aa1aadcab78a27226096a8ab30488814c35abe895b5d6d454ad401fe8c3396561a543d54c134021e6d518c9404652ee58aab28090d543d44e4 0x443d5f5c51712514953ab662a9c04783be39d9ca096d973c39363bd613585d61d5b10810ca5392e84d47e4b0ab58f2f0f65a9d6205160793e0038f80227987493b239038dee53815185f806ea91089d418318795508038f80e40e3443f1451cc521a2f852803e11087663fc2ab8e2cb6a3ab87c5dd4e4993a49ea6e547f44b0e 0x4aa0c0cad394c832143179b68931988478dc3b82d6c8256634852587f4d5fd8ca0956e55b357816285a49f00e316061a21e2722600135b7672883ecb2d9eb6e2d12a68bc40a6c284800b2ca727c0bbc6172183bf73ae38b2daad5e00f8670d2ca2b2729f8a697621dc97009dc2a22cac19c8dd51cb89d41836ca3e23f0e41fb5 0x96abc8b2aac04a7badc28ee1baad4362530970b02f5c6cc7a4aeb3d2c4ab13a8306d947c47e1c83f6a887b2cb892d9cb67a825a35b7156af05cee109c2808608d0289d5a8b6baafab102b548a161053dd5f258814c3090702c40b13a149ea5d4882601566c892cbe852a9ce96a4296d4110a5d6d75d89fb2b2589d5c475cc7a4 0xa9e8a7b2dd8ab72cccb34ada412f79d627564c6293211558926214c0553716e2b02a80280888d62958b561553d54e25620f829c4a00ed7f588561353cd52a5001378adfac96a1f5aa0efadb2b322e089c0bda8144b17324bdab46a3e2641d5c0bf9a1fecdcc498a72a818b13280592144e064709c87dc000c673acbea782cc0a 0x3759507236e8e5db9c02f71cb7790d596b2e6c9e45473ce599c357154e57898268a331a03f81852148727584e10d3b3956394e2419aacd12c8ae1a96ab11a37e50170028b3c8b64ace60bccd921d5ce51880dcc40a01a10e4b0808a0abdd4064111355bb95b15290272865ccde3a4150159a17335912803e99ae16b32a920f2a 0xc98733c3ab9ccb25093d6535a1972d53d55ae51380006776056581cc74c0505370b5626ab7728a6d65cd9550b8de4598d7335912a39ec0acb03986780a12cd500c82226ab0e1b15290270e4594d473b8e4f53e85223e264ac0acb0980a0abdd5355bb9453a4ae6c9e45473f384253335912a37ed0055f921472fc0bec2aed4f3))
(n (l 0x456e527ab375311605d094344049a148e77eb301372a4d4d81e8302a5a2784b005fe39ae7809a2883edba7801a128124477d04008198502782709703c015864d8b92960c0abc036550870d40b184ef39a6ccd644ae2bce731ac049a147570190446c564f53e85223e08dea0abdd535512fe3554e060540a264baa008560566c5 0x24c01d8eaf482dbaa00f8853553009b2e0eb952e48ac12c48a3dedf373d14677c954907daba896ad595d413593ac642b802257504d518b3629140f90f0aa08e7948a1958059895815cc96941e19ca6b94be15c9ad6865008273b366569a5b08cef7ba9c8a600784c41b94e22cc49352749e8302abf2cf0961950e6d98157155c 0x905b241b20614738c4bbbb8a09748a0cb86a32fbc6ae1a899b22aa7aab8aedb2f95bf84b95a06269b5463220b619cd13d07715dd56e920cab22903b6812c33440c0c0e2c36b54da778d50659391cdf6629155158e681423344e42b86a7aab8ae1577f2d94b29a900b11546fd0153d14f65909152c48a7d277538958258695375 0x9e050a59143232fb748e7592cf4d14183ba30cd040cc011302c42b29aad8a498eae7a29ecb0125b597545658025e51a94972bd0049062f416aad630ae700c2c739cd33a0cb072c20add27015c352609a283070c3b410330f650c9c4a1b126290931304b46ac48a992a71e1980888552e55f13649e83406d518c9dc53056a2d6a 0x4f55715e5e1e44054f4507098143113e015288c422e58a962457c94e45389582524c01dce788a8c4e00f8466b59554fc542a263561b6a4522d51e0600fc402ac4152f30088aa6036d48845aa4979f47ad5080384c0c414354bf1b5007d775072cb0b0b28b28dc0e6213cde45c956a35c2151cf4c99228eaf2c17e558153a49ea 0x49d0b1d07204adb23a066085025e14c3702b3d5729cff432a7920152880b5caf794ea40452a6829c8aac6cdc5ce9354ef8a9559804455301b6a4422d524bcfa3d6a8401c260620a1aa5f8da889f90a417e1856d9105b201372b1029402986e05699b65cf223a8b5ca73ec73dc2b3d0caf55805a37ef1a9cf3432b9aa39de86d 0x417f2451cc01f009f83a1e2283c0fc402ac4152f6e906c4155225a113006cf01de00f8bc15ae59956951f1e82ed15e4b523f3b436fd3c947f731ab05c4bba839658585561651651b8b5944279bc8b952e4ab51ae48acf2e10a8e7dc2a19c42be612a56254187a3053954c037aa3e23f100ab1054bd665ab95b39f1719524ed25 0x6b969551dd66529898004287172aa5f072a54a0b5caf792641ed0ef6f0b3aa141784c056d9685220dd2cc520aadd20d882aa449300c3fa107cfa3d465f89164c40c1c744cbc22d58c14e45300bd2e4a85e452a80a8acb0049a940c2d08ac1cab42b80a32fbd02999220ffd040cc3d162454c002203c30511438b9552fb756905) (l 0xe021b411e593831320294e3b04d169c41406b14fe66159350355955230970daddf5bc56ca562966553cd62ff4094f753fd66659a566759a156e5c9943f51ed6f2500dc7cc2cea851b35e12f2d02b1829caa601bd51f11f88055882a5f8cada4a09891456da4c54ea8bc220b3ab785e11829806a5030b492b2e4ac38bc7a02f05 0xa398b08b64aca74ccb0b9d2f1e4e2b6c957655406148063e8f9892e00a9c2ac4b2c3e6300a302961f410e0b9e74ad4d72107e3681d1642b68a7134548d0356207aa9409e14e559515930a1f30f0515c6078749df3a3a46c49793e2c2800e90357614281e0acb00ac8e006b0adf16e8e8f8e8d81ff711d0340c6c745c0c5d4f10 0x928ae7080f3fc7d889283875d4e8550d33ea311aa1c6c8a966a9a0eb5b29eceaf7b060e01018fdf48153f481ab3c210e3aa7581c42152b507145ea310b630c0e9670b354d05560f2b598c4e56dd480db0cd8ce248f2b72a0c8ce2a838e6b66141018fdf6b0f6084606a552c6560c4c500c2756c14a447ccf107ff1d3b1d3726e 0xd83e0924621c61d19252cd5342158310b89d5c25070065c9ffa24aff2cc4d02b6634510daa320ac92b22a59b583a552458c142454200e042e27570944473a8e3a86719544507aa14b1823456415ac0059f56c8c410daa1c6c92b22a552d152cd5341d59398cf67088384495aa3fc64573d4599d0a74ac60b75a9d3f00a338cab 0x7197fd0be80840c9cc00575811d8c42087529b057bc2877098e3204243860acfd16c208752abde02b8346f15085b8c80212b6a2a39e90238930c4f141882832ca20056de286804173e40c8d31bd821051ad7e5204e522b99af2a12ae4b4c9e6f5007cb343150159cd67159c971259cc12f50553e52a96628eae812b1d6c55241 0xc7190214c05915eacb61d4aaf78346f154051392fada8a41b8d08520137aa12a8e7e7c98c57800cad441bc55014a4020b27a13be63d68f6084146b5f99eb4042bbd0620a0cb00ac1a378a1ca831b6240a0cb032c0ac1a378be3217d081f54633ba9831363108210041d48c2cfe1a3b80a6a67ad010aef0d4842c28227dc12e4c 0x5d6bfa6b7e9a027314cf4754cdf29d4f188e406eb34e55cb548103867d627588d0c58d9592514e12a00fa5c2f574331885305189a0a3a955ef7a56d5500776d6b98e774aa84a0cef2f5cc173558ad03330d05a0c62832f035f703a9610b781496898346f1540518d03440502ea00107519dc72970535b5558c5ee00b8cf012e4 0x3d9dbb42118982a9eaa82aaffd36a00fcc050140842fa7fd724021048007c4229a831b5e473d4281185311e3142bee208d042438270d7d9829eae02c6216c208cb01a0745cc841664000e218a80aa12b37ace6b38ace4b662dcaa9ea825e068d13a9d57446a02889b218abbac6ca17ab24abbaa80b27a13bc045d697b2861b04) (l 0xf04d70b97a887a61d4bad06200c6f11c668260543157959cd674504bc75750143956b0c6a49966758c163252d8b2287420059cc8aa98650953d9d6452d8401435322cceaa02884535cc1541557fccf43610c58d959256b0c6a49963050c82e759e963734b72d5ce50d8a023a969954c5632572d49825ea9fa8c450d0480ce2c5 0x2f4c4515fe328b0aa9d63072b5ca966d61b33ad526599d68a58c96ed54314eaf99251616b4066e6f174c4515fe1b1bf6d0f8ed0a8c438e3a565159352cd534254f67108b08ead819b94548a2c74aff1935cf51667529d6ac97192ddaa2bcc2c2d780cdca2a4515fe1b1bf6d0f8e752b42a310e38e959352cd534254f67c7155e 0xcceb452c64a010cc3a16c2cceb990155e567159c9674504bc6c3a636510d9256514b36b075aa4cb19299596c59143a1002ce64554c32847a12a7b3bec5ed4eb78eb5836280acf4a87833f0c5eff2cc4e2ab96a32fae659e7c15ee3ace553c623fa8e38e9419d982ffc0c8ae2598c535c4d72f5bb955ff6a8bcace8a097803f16 0xbb41fa68c76020d0928cb8badcca0907251a9534105e3aeec1820aca601a1080a14413c48d3a26010d19fa3890c42d8411864eaa87aceca552d651687b2ce4a522945ccd7c50a1d106a51112e5c64115545a1eaa14053dbde0afb5b80f14762242a96a28b43d140474c43154548a2c6cb1d2bfc64959355954b36b0d99d6a932 0xbac7d5fc594b8e145828c93054bd6295d090b4cf8191dc596b2029bc0b97528ec4d561e0aff264a75ec9678343088a6fab540e91d5884a5206155a95b0437a448c028b43e967654d159050d1340cc9d452100711252611caa8ab202635074090c9867192ddaba1251d404630b1aabb4741498268aa228c450d0480ce3153d9d 0x2afb2db8b82a9481394f2e661dfca8fb0ca00f954b8145a03c40151959f168059fd54b59cc12f64def5c59475753971f5241dfd594b30ceebe112fc05558b7a93868891cf8bd51551191e2ffca13f635420ea32bcd547f6b0010103206e48cac992639c5ca390fd2dc1b9232ddaac9df4a68bfbc49823ae868d7f08a245abc12 0xcd6823bd09fc9e914710d70352911f116511bd9953b062ca9aa521bf55c14760de96af3afe3493b41995341a94188f47c18140347700683d23890500a09e22f5e0c59f20646a20f60842d7e8994740528233f711060557fddb56b9492ffa17d01081939800aeb023b188410f7536004243860acfd16c2087ba80ae4015ef2cdc 0xbaa056d6a9277aaae77a2e6094f5cf169a1d9302e3332a2c1ddc0963c00699f2665428032b1d8f510d68f60842d7e89ca099951606d80acecec58384444b971a64605b8555ff5354f756b941a147f30214c05c555ef780420285104f1234e761c9922a19fa89c00a67ab80b1885b1861004596e1559fc255c96993becaa95088) (l 0x2a32b3e2d00b3fabdeb792825e1e2b08ac22c9e84efd6981a861b045d4b55afced3af248ef9da333ea2c2c9dab94b0a3d058f49ca5389398af60842d7e2c2c767c967a76afd2f250a79085195cc538930c59feb3007d3b53b368cb4c8c0aaffa78a332a0b3b2e4b3cd24ed21077c14760347220fcd6edaa9aa5501c5c0afb2d 0x14c5e882308af3e0742d93014d502109c3053d5c059e4f77aa080c83dac72aa52cfcb702a2caaf7e0c4e0dba09041381298bb30280689417441181d13860c3b564c924245c4a233a23fe85f414392298a702bbd71c4820120f6aa52a1cd98af7b3c56b61a33f4310824fcab3fe66c9b0ca8b2803e0d0840ec0380805a03c2008 0x5c567150000d08401c46564052d8c32f2559fd321201e4e2ba2a21bc72dda57bc62c824ed714456b59916a031c077d2aa76bc0ba078a878004d00d08401c465533202848188c3193bc94042cfe39aa1401f8f546431a9da420e3b010684af450d02c1d831380742d89c2085831e00683053d59e4e0013212004332b2820a000 0x1682c4cee1daecf53676fe79543cdc0a282aa358f7807bc242a68a2d01c458a7ea87e95efc1143a52228b0f1b7efdf85c9385007d3951bd2248795dae52ab57bfcaf7ae7ab62a8eaf9e288cd19020191111c65e987baeb4018de2d1939430c528cad00b36a8eae2d100545967c561967f5a05412f05d0b0c81436538a8741890 0xddac1e573681442d5027f3dd4edb857398157f8981215499446092a8401a1af7488fc27e9a283810c5eaf328e668bb2600f98719aa68a347440a12146756c13504d145a58cb0fab6676cc0479769ae51d368a3474d405a43eac22890b017ef062db156c14daa862445770310b62cfe2bfce52a6ea03ec0e07339153451214675 0x13c23cff0d028b08edf85799146bceb823062f464e5110f9b5427f88b970bf2d8cad98649c169458b162f51ceee5aed7295345c05484077536b6b9892ad0ac8eb242dfab182b7a9382e619aa100714d2345111cedd9444dea87951958c121ab3eafb2b62a21a95e493c68a0e2e383551cf44c6054b91a2838b8e0d5575ee1533 0x2a7091164853fd5a05008e62c5c722c88bfe22f52087e96e0dc91d510fbb9593bed4d17f78930485d0d1afe19448b578463954e00d2c0aecd0a9dc3066a99d9942a7b195ac41aaa02c24ad99e4fc698a5801a586154e0d12cecb222c90a7fab40a2a1d112f4c888e329b2fad1b156f168ca475443ceaee1509fcf75ae561a47e 0xa52438771c5427ab80165469281a7ada400a0551b5a11422226b41ad04a7022843d61a34842726f518d4001e08d11780cb2f01b0189a894002a3ba1731be55c90c2a896d82d8740ab0ea1110f59fd4030422acf079f167e528d72d1a28aec01ac84048adeaa32b402cfead0abecafcae7aa492e12a0d2ca12910ad16f451e8d1) (l 0x208ee784df51d2a8b41177512b423f4b537ab86a837bdc35545bd8d9e426cc0f14b1cc2e218ba6ae98b38ab68ab57cdcb52ae14a5223e031f0e67ef9a2ea92d08a902d0eb39d04a483ba688547568659d158d54556855031463b4028003b35be0d4c0c4c902bb0ba0dfabdc00cba3f0b41a930ae2ad0eae1abfeb87ad0ca772d 0x2688e54d92640b1b5bc3c014170131e0d4ca0085710ec2b3d2514142d82a4c6d2708d972409927bd5e25b98aa28a4294f1701a9a828c22400ab5fa1cc314a409c0d1a62afc05963d04b27b86aaa10a8879747e556afa0d44bfba15a05bd1016f7465778ec812094b19e10e4c055acb40a4122285968cb817f343e31ec401dd32 0x841ad845f1c8b1ca28285b05498da4e121c68141ab9526c023bcd979900d6c775cd02e660b7c4f268141ab9526c0365cf002586893510de14a78b3502bed732e1aa7d2aa8be50f855afd12da3089002b65a0551d2a8a283a86b2a6aad4aab5fae738ab68abdacdca5223e08dee32a0ca596d120255515be433a80689a054ed31 0xab4835974390388ab926d5512db6554c85da10ab6148f0a5006f166a16bf94902a3340aaa2848a97aea02c7de926b7c4353bbe68b68a776c252c9e91475ed67359b96a55c2940606652018fa3e2a770288de33a8069a2279035b40ad9028235b9ce700a9da624d11ca9b24c81636b78780282e0263d40308e5410e11cee739c0 0xe82875a10a4cbf206d55c379511427abd255b4d290505c04c7cfc06ce241791a45d00a14413c48d3a1c54d6c794d194f85239da053800d8c779cd01a4084ef181af8f85007c32c45f68148344f2ea0783ca03582582083449a8f8521be33088e82aa8a270f459c56075b223e4d010145e2f20b270b23000017ea8e3409ca78bd 0xa0d0422f68be2241ba0e01b06001973e1c2051e22f8b2b3402116e8780143664508e01b004845a055250682117b45f1120dd0700d83000cb9f022fb844e11b2f718ceaaffc660d0223a0aaa289c3d167154294675b0d4846c19e400a4b0250641a044047e9080dbc08eca6103648222b3c1f8cfa8cea99631a1380dac26fcdca 0xf9a36a1411f58cc22006b0adf16e8ef5a7e03670b2f5e421b6ec10e20281af4d40ff9acba0b60d4210b8d2ad7e014715c4571945380154e132b8828d4aba6cc0a011ee0e11a05d195184a601b1a7c38452545281041a086f0cb117ce023ea898b2b340211024b663c00a0700d80d481211ee0e11a05d197903003f94d83c4aa4 0x290488a165964fa501b9818080b175a055aa5e4c055ac9988e953b10028c677bccb7d70b9430b519dedd5ccd9f54305f28a59c56a55d354061488f82966ea419467500c5998504b1aa427d17c3e14fa52b9aca80c11bd205a1d56bf7196921aab39d04ab57b70ac42902588ff4d02f88531c81b156d54e0292bb845291f5761) (l 0x70de7a6f401020a28d0d55afcba3fea6dad12a892e60ab57aaeaac2c668a5bfd49079194533d2a4ca8daa46ac9ad1ab45ad18b472824a61441b3136024648d2280cb3cea77ecfe055f89030eaf32bd0a0160d5575f5014010584d64a9ea26089677dd7304e068d355ee38eb44a974a154f4501816a72871a94a945043be6228d 0xf6c1595100780c6f1630416c04069c9404a0b201439208087dda1c5654effa602b4b892c289be4270346a4a7a1ee21ca88796844143221bf146d527d62300c345bc05be4e8280105bc4e828059b9405901dd5b89801439209db4383a3ab4a2736750d1a929e87b888796844154e0c44e1644bf166ed4964d4f71c65731512e83 0x86c48c90f078360b230b2734abb56b80006a084e126a3217687293498153c1615c6f99f3ac481bbc0d9c14125553825b9ac00b8ccf0395bdb0fe110677439a7a8280d74f1265d020c035b01d6071535aff4e63c8ea0b3b0357556ad3288095a5d39c9b4cb8401838bf55a89c000318cee202d392b4b2804e0502a0285da9291c 0x2582987618a09f5699670556a5d2028271bf57d280034b649c5144bf06de64993a6956b5505f69fa4f9099b7a959e2909e956e502fb6997336956580241bb82458636a8b3f180b48404a84d5a53c265736c52d45335c52e9176715ffa1d467f31d7200e832009508890ab86e0d2f23d2b3f2025c919209db7d54b40663422801 0x9d2ccda35648702cf801d212205250c880a4873845b22b56546440d8cd811034caa4a8a15b4049c904043a3bd582f70244258e059f002456fd6acaadaa37ec987b680902808087470d05d604ae7591ce122fc51b568953992a6affab4ad32890a056cdc7c0595df55adf4a0504e00024dcca33bdeca5a1105a409623fd34cbe2 0x52d448bad198810b8ea026ab15a4146cf331520aa7002039f3da895308be6f052c2e57ca786c7622c542b2465075140413e962c5042026c0a0040e92921b6b19a21711544968a53ab5abc6437eac43484785c0526c0a4a699733ee114a01966792a1c22c806f608b7b31595ae829dc14034512a3413e447384814da657a55b94 0x544199a8f611cd5d8b5c02b59806ee29705b10128dcaaffb0ce0dfcaa2f947a54ff58d15a3108b43394a3d70029b8b772ae6aead0607524d5c5049a9201009ae993daac820c02698a16a038e50e3529186d5001f54f4c63c8f118ea556ad328217096750ead32d56a29289c0255be51bb610fa0796a8cee787c862905a4574c5 0xa6bd400e6568bb7a2d4d601cc480a1c5ff803eb60e45d6165854b95b454b158258ce401d32a54a56515b5545de8029e331e2f3768f1596851f26802d2c6239ac6906a052506fe8cb775557553141af85a3946559ec6a6ac6eb79ae0eaafa8ebb3193d6a8c2708e52aaca6a09a5cd60d1c757b9c5f924283476a297e7383c4e4b) (l 0xd5c3540df8b882b86e595a5573dabbe970f55a14757d717575d594c2093a1702c900d064f1f8e74822a98b2ba874e412d281c4215a40660033c3d1d655ae142b7801f260c105e06c58997aac6a19ca4a9d6a9804e7594d68b594d41bda4ca882836f324c9d35ab5fa82ab48e99e256a09008228f1d8f1bb34513f67affa7acae 0x8cbb490de3d2b68a00ee42550aaffacea8eadf8b882c26a49a66b2dab0ce982cb0acf2a16a83ad08acf13f416aca925ca2da9453ae302c0b22ac82a437a5eba9b0dc4514d5657580bcdc81b54632dcb7d55b55b96eb1f255595c25080a3e422cea3d2b68a00ec1b584df72155ff75d5c954cd530596d59e59615095a05505571 0xff8202e93625450402d3cbf2297ce570f55a156afe8c33591692594d70c520aaaa792d197691e955ff5595c23e4afaaaceba0a71541c18fdfbab02f684fcf2566b7392a2b3c3c8e28baea3aedf254eb20925d602f336a8c65b96f9298cb72d184faaaacaab2b84a10147a72ad00f219214aaaa30a0a5168e6ed28c90e7d8e405 0xb642d4c793cd8b9a5b848453eaa7959975354d60cec2bdcb2a597f454047e55aacb61b86fa02e1cab3a8e6d24378f4b882ad0aaff93496050389325b500c9645c024008070e939270a481f55260c92b28af716654985a081dcb0ae1639a4e14904229f553cb24ab32ea68243a6ebacb6b2ca92c9ee18632102e1bb072228f4aa 0x2d5c01af0c43a4a9e530aeb79d569f55197c0ae4055952cbeb02c8aaa5ae55e28b38e1bdeeb872ad0a437b2450d00c3360b4729e53a44c1665588820444acb25a7c94b6507a34b24beabc564f386cc054620e2cd8b808f080e1d2724e1490125f55e2b279c366a88b423ab9ca903b619c19db454047c82aab2ec7202caca6dec 0xa9be2af92839b2c0a79cd15a3cde8391e6b351e3c6cb6507a34b199125f55e2b279c982ccb80ae04a31d15011ea5ac82aab28397004bca352960549830ae70799cd33a72a798c047dae96054989924d0797d1779e5b31e95557083401c99675d5528c80fd8f5d9c70d4f2b940fce5553439eb3d8e4059594dbd838f58c179f96 0x40840e25cb2dacb0a84aa0aad964d3805ce038b362e262cd33d18b2a28a423472b72ac0514822822fe1a058c7f0d001156305adac0510f863a6e8e5071e461d3259596030eb79caa23e00f8000f7600d7e5885701ce89829ab4728a72b57400e2d8a3d4424c1fa400a0cf47608b13305127c222caa81b0cfe9df4ab42a75b86e 0x7023394d65257b55bc5748a9aa10719554234b302ba6ebabb4aefaa24e9583541a266a19a3968f5df94982ceab3286c58980ac8e81cf9a4268a071325090d20420712e56cb269e5b566b961403462ca8a85aa0ea5a13ac5352bc0d7ba42308c3db3c91d58c16b610d8cfcb071e447c0251f2b6ab932cb6a79dc071a42d7e001a) (l 0x77c415a92c96a5316bfa3d64c5478b994c28c035896e41e836ac9fcf47941c1e7f22847955213ea4004ff13a9d091df18b2f9322a24aa578670e51fd76ad5ff3115248456d95cfd74855abe96506d5e3ae2dc8b6d2f08a993eb6a89189daba910e1c3cf6b9159c567d44add4000d35c3b15f251f11f86211b290881c19b6f1b8 0x9aa11eb31d233ab72ab6761a9e932583d1e3b074a675605accd08e919f53d16dcb100291de567d4884a69ee544d584480074607141156554d7b2dd20f9e257a92a11f612803e1ebec2a0b7e888cef4796984b0a8b5f1d5fe61145221322e1e91435a8f439eb51696311e98571114527d038428b0aabeaa90fb4f12b906a30154 0xb423e055007cddd8a46453bcacfa91094d226ac224003a3038a08ab2aa6bd96e907cf12bd49508f3d3e16cec894814f628a444d59142d9d29a2092fa956566040a7b14f4d8be4359e970c5e68a4d3d42b6c2c403f14105b1a3a43c3a28d78450ea3084f04faa31427f1000dcdb2a830347486cfa506e6e8268eac2d146bc6a0a 0xb33d5e20944c80cd9a1fcdd41c093b4207aac36f9d5b40a7a9c08accead5d276b1001c202a2dcdaba04de3abdee5b0d43a413f9d861074a16de657f02f423a41f3ec2540545b9b5742dbccafe843d463abdec54301acd50a8c5e68a1ef880c81a305b59565b9559d56816534f72a26ac224003a3038a08ab2aa6bd96e907cf12 0xb6b340a08cce90035697718c8e0a895a11f02a803f47ac98b27aa645cc5bb859985040e0f59a64476b550f07c69abf95d4447441627554bbca21cceae02c46a578a601db0b100fc50416c68e90f0e8a35e1143a8c213c13ea8c509fc4003736caa0c0d1d21b3e941b9ba09a3ab0b451af1a82a6a847acc748cead42b72aca89 0x9f059792b2944360e82d86aeedc37b954f2458b9ea72945bf8fa513aa80a0e044f6a9a42dfea00fca6b71e447f557fce39995bf552bd533d566454514f5d8cff4e92228b7b08014097a3d6e8ed228d78316571a82a6ae0aa11ee919d5b954c84d9a103d544aaafa838a612c2a09bc757a28b0ea015586b2005047563ba09fc50 0xd65d54294117b737dd64a524e78c392bad40b8a1ca502ca966057715ae2d7f2f2e553c85105074c0a1c70ae82b92aa92ab70dc33cf5394a2dfc7d289d5405070227b54d216ff514c43007c228e2ba0ac422c54d554a416a97550c589d5d0504ea0baaa889f811b652f0a24aca7afc8e29b008a6ab2eaca0a862abdb6d96e5900 0x9d49201a9294f63b73b954855112a9ead9ed6ac41d057256fa5523d35552905aa5d5431627573160551129f86211c2ba0aa47889e08bd6ca201044f6191394d65e2c04cd6be3cc2493481c186e1c08ce5659555f057755dc59815105469ee559754f2218b13ae78c392bad40b8940b2a59815dc56b849b9564a50576dce2254c))
(n (l 0x7f6c201222044d48147b3cd07a3cbfe1142143d96048316a52728887ac4be63229e15ffa3168f509fd9d5b955b3420a22149403918b155f537b60910803a75f0911f6e3d535cdd6e20e2534ab2bdca0e9cc201223cab0aa8880370551356a9192c3590075613f803f59ac9cb27ac0aba92895a3c5cf0754d554a416a97550c58 0x9e28253500808041490f151ce5c5169e5f914bcd8c5d4f0593942e1edb32aa070034d70ee5e612aa99941d5a3d58b14027b5c29caa8122208b170e5c88feb142abfefaa90aad65b615535b89ed31f8e612aa04c1d5a905a5ac2a01b82b88a367d1e5d791da70125e8035d305c19bc5332a21e29b4a82d4060cac288db2292aa5 0xac714cef5cc507e0f625845286a1b3535a12e44e987470ff053d55f5b3551954c0e9064464900756c417309fc01fd5d66b546540414cb0c5c58d1f2194f7185c39a8f708b773cab27acdcb8a2b371d55f79314c45493635d1956af52bf215c7571f50ce5f518964d2c1949e8be1440922e28bc121566254e960f49d2aa1edf35 0x748d6155692326ae55c98aff2ae632fe4883ffd8953028668bf2486557fca2618ba800fee2bb92b1019136ab8cb67153748d2a99c9c2d9a32b4e2d7eb35a8c8208b8f4c4b25a1796e2b4aa441e5570a6021545cbd0262592d7d2adc553d5301109ad42ff7955c34f270fd82684220a1afd2a1150f246566259ad582496b5346e 0xd3594aca80485c999b599d40e35c28d6bf6e1511599140db89af4e94da58ba178feabfcb28aa04f75b3c0bcb350e5efc2e1c8a1500034acad40c38abae7836927ca2f2cd4397bf0b140025aca0e87b3a2ab98accea070f739ae6c6bb12c7ea206f4a55afc11710f140a653a808090dc2e4a85e0b53638b322a78a0cfc3178933 0x84ff8aacc6432d05d2457fcc45a32ad5fb1aec4b86acc4a6fed39f007f0e53de6589ad2363e515935486f1655c5514e28d5d633520f2486557fd5658dd63856ccf77810fc65274ab11985172ee902cae3293a5608cc28b977481956c6a283cac86c74889d66956616645075e469d3b5473cfe59814b4290eff2a75ca2af31021 0xdadc49ad4040e65304251ca0ab5fe843d143c8f7f94358e2ac1b5754f7d893a08afaf65ba43b0d2ad90b35abcea6f1255173692d40e355ad0ab52b7846d6e234ab35a8081cc42530a35afc11f50d64e5a121e4c231c55754930d8760c34f3aa4ab8da9d85a14733deeb88172f655afc1afb0059aab52c586f0e92401d5f47b42 0xcbf6a1787c1dac2173eb55367fd201326ae55c98adda3e06e35549721bf2441ffa6050eea1440fd19de499c6af7e2aa432abfe493aa67aa220b42db6b0eaa4549eae42868a6e5088e629807a1088286a2e3d272879308178e915d52216e2e38a6839267626b579d4de24aade16852216da8b9b1d85a96e401c498847c96ad568) (l 0xfca2f0522ca9f1322cec11623fca0e5d33a80493f516ae79899072653149aa3713f59a56515839039b0f1b705748173e04ce5464dc380485d394c533ace4f8780e0a5ae2d7fb1c98a437b54047f1a524d47f1cc4314ca600819122093546e0243e16178d22b4eab72e2a183a72601f3c5d19b7fa7928ff2aae2eadc2e4a85e3f 0xc55486524ef9557fe4d500f63e61fe0c372143441d6f3459b566e5d6174802938286e039b4a2af31f858a105a81c00d0e5ae2b0a49ad7fa22473e5655876a8783974cea0124fd5a94f31320e4ca6293546e087f1f174d2a0ecc553a7eb28af487056b081bf8d7704ce5464dc3a98a720121726174e8a133a81c6b851ad7efc2b 0x2a716bf59ad66d59b953f5e994da9c1b143dfb591147c47e3a60b83378a93509fc5d58dbfc357575107c52e026ce9b5af940e35c5afc4317464401fa9556e21fa1b91778085b811e2ababac66a41e4b1054bc86524d5ff54c438a29bc08d245abc92722566952200aa9ea89f52794d574954532200d0d6e2abaa922829265255 0x8a89200c1058728026705d988f702012ad68a9bad16b8dad42a1d7b628442e5031ac008510a9b2d14a1f1ce56fd57b42ebd1a0f918f8f8f8da895a1d43af6a50b16b2579168b500a4aa0eac29806555cd1a8234ae42ff854d3a236a2dec1bac29806214298aaf9821955ff2cb79d5e853b0d41d25c2ab57b4aa716d9aa8e601a 0x6e7780f2195009b45996148d64060cbd87280817eb2e54e152f5a2d41df950f711d90521bee54172adccb9552753544c0790ca8241dd9a5594110c9c053380edcc7293c6416b00a5d50a2142dda21f8b28cc4d9432346021f154a96a250ebdb54d970bd68f5a3968a5ad572f50985e2d42a132a68aa02d1aa2231c5a31432b32 0x6510820b07c701762e03438dba3091c6ae029cabe16022c1d6e239eea9427a1240f8b6a70145dba7ad2840f0c67023bf008f83af6d550d5355475d865175020701c040670f751989b2879b5a7c539870205894cb14242081cd4d51301e432a09077669548649406626ca6703ed9e6d1e2eac729a2ec8287085011a9aa2619c07 0x5d785dd9e657a95ec50d97a222e9c2416ec014c4aad0615322aa3aa4ea1caa72a50169ff0e235230972925a3543ad375c214f300c53a2d62ff66d6a450a568e50c96b854ed68f550d6905519691518844da56000a440776c61466270a142d22b472a84ab32add6a450ebdbd431509147a8a6ae34cae0a90ca7ac5d998f50c16b 0x986028ccf122a5cb472c5fe472b38b52a854b49ad72a19aa88b48aa78b4828e72a1ae9c35c4ff33e5e4cd10c85e5b2a044238e1abecb3d61304bf98b64549e09cf28eaef12e54a552754e54a00bc719c4011526582f0c1f01e1aeb9ac8e1f2b6c67c9c8ba07862aba8c014d9a8282efc23edc24b4303625591520c5d558242c) (l 0xa0a415495a514fe5a68a328bc74783388001a60c50d517551976a00a6cd035d3c31d10814d5dd57b15935278caad24a1d7b92868b5d28a69ead22b12a91839551ea6d6a42d26a418e126e8a2d1b54b5436577d5de324a8d23e66179e6486c0c74e22ca52558a567ae27508947abeea130c05199c9550e1614324a63a2e95255 0x495583c07863876307d67bf008f810583e02073b0ae3a955918ad729848fe54a13d09223bec6a8ba9ee5338a0ac46222101fcafd2a7ab14aad3e1c13b59cdf75c2d4d971c199ad1eb17fa7cb16aad7ecaab2ea47bb3ea3ab84c30d691551d694557fea85a495c674fd6935241d4a50eba556965af17725dd14a216a86cb6f13a 0x21938eb130ce1f3b03b732aa4f0d64e622c5c017be7789b291ff9b2010ffac6eaa9517b64dfcd970883313d564c639b2a76a2216bf23991abbc0f152d57dd53057c16145608a91f3720417ae0f89201e11c71d51a53013f4b3d713a9e0a5195ca9ea87c71d56d4286cb84898883382f4c265ca0aa78aaef89423161c18ce9422 0x18ba4651a1962d063557320c5d558242c5e185dd80e020a0e9e38485550516e03a5338caa87aa3313d567d569ff0c8c522a9da9e60191c51d69458bfea95c8d4331520f8e3a83c2192c5b4a10a235cc338caab28acba8b8ac0262041418854650902f5dab0b40be307db6b14fe54a043289867195565d61416817c6d58d62cb0 0xe11117551955c6800536681ac5df98d5ba13516c1a8c496084559e0e99293c7b962a55afd4656555975a516925a4567314c8f7138ed688903b58d50252e454b892c5fe1167d6a851d5f000bdf09bb3bcb4cf649a2c00e3aa669b24f590ca62cce32aa99291ee1305e582246e86627aa0cbc800ce1ae93342aed51ec59f3f3668 0x33812195501143a444118ae04db8a2c8ff1d80805a33ea98ad22b91a922a130c35aa162ff51d6945aa555ff0e55e257797e1924589df5c3138ea70149514362e22c58622c76c9134577d5c75a8c4e3f4a05ac27783436bcaad006cc3876307816728ab5d0033c02fac00ecd6f9ae94b57611e13342f9c084c9a29c5ea0826097 0x92c88e102428b4dd02075166e354ae55162a146f0d649ba1007154c1e3a8f53fd426550a171365a497205245569f78d4043bc8512a1642349aa42f3c092da504527d1cc57842d84dc2d0200e2a9d067d0c837d22b47a9fea1f6c2e26cab4fcc590c8ce38eb3d6821955245426186b542a64a112925c8d48f731d17aa1d046744 0xa15b751d5c130e54643bcbf116295186271d45f785dba7ace06cc5254ce200ae80d145500c5f58d745a1d84784cd0be70213268a717a82099542897f51ec5e9ea3436681ad8d5ba13516c264a1109e32aa072084559e0e01de947aad7ecbad24b48ae46a12053a5148f7338090681da9080382d29454c56915c8d47314e2ff6a) (l 0xee8082e354a90306a95caa2c1bc27d29484003c766aa7fa85c6e0e622c46eae00a587ea8f5719d365a495f855a7de355681da85c1082072031099542b8ce9b2d24b17f808718dbaa8eb4a2a7eb49aabff54aec75b41cabc0a7d3c17a0ca9c8874219f4b123e1e2814af82822ae41f7508b8c78ece551d69454fd693557fd9f5a 0xfaf9fa50a1040159072c20a1ba805d341bce438aaff2c6ab1a28061c277508d835b8d4540651a234b37ace0af82be2aa029f08fad887d8d2ecc2dc2a1e070010cad45f9954fc013988c90a447557c248701ae207964fff075649493ab0093eae1582a2c1500c6eb00072a0a0884f0a8d80bd3868875e90436a92c88e10243ea6 0x98bd5137fd63a5d4175ae39500e02574d4a0603ec60246935472a1ac088285aa28a81580103c120bd1ebc85543a0037b91532d4350246079e0c0a524a4158661e24c5207e745241696128af9acd6b002c70a237994ba72b06babae049cd865b1151318daeaa1ab08a99b328d3dc158650a8398bf75a49ea7b5ebaa3049ffe608 0x68e7d84b35415f96774e97185423e045365f54567563d5097d69f625409700f5d55aff6b53416736314c272216573545426ab5f426faeea7c0561655259e562d54694ee5a83ece52967758915a876153459ed55256997fc9b9435519c76acfa84fd6affeb871d225621456248ab52ceea4900df6b4b0063eaa99cdab01ab0ea0 0xfeec50f03800866ca2fccaa7c64b004d0fb9834d0a44a144b59fdf490e035c40f2c9ff9452395d316a0efe30ae23b47062e50a716f415ab08e79959262fedb02108fc09c3e8e20c6a8bf75a49ea7b5ebaa3049ffe6089974b80addb00200ac151762ed8ac5a9b8b20574deb58b5455595d388ec5a9643c5586590e71d2c68a25 0x5ab19abd6b01ac7ca4cb80062d6805c591a283bf16abd6a2aa87c98b568d4b21e2ac00c6590e71d2c68a8e7d9aa2578ead8430c23423c385d8ac5a9b8860183c084e3149c4828323f05654205d8a6161e01e984df4c819234548e574c5a83bed12899b127ad62d5151aea17fe137c0c010d852a9f97a0802b0c2f4e01817fe87 0xeeb38821a8200ac86576c5158a216d5131294a837e27752865c3098d520dd8b0996089416689a5ae87400d9a4ac441ec9e14c64f4a8ba8a3b499786214b9611c3129f01d0a2b11a54995ba2dab3cacf4afdaa94afeaeeea8379fc4d900408bba958d50f08da2b97145b14304eb0e646aa42f818ea4a98c9e94026f049952324c 0x8cac68bc1bd2b1604633b8c036c49f845aa0635d4041c47d852a9e210200ac150616c5ac5aa7d0a231a472028cee2903c10fb137ce82c62967dbc799f6b06fb341ce2da39e7900655820f6877927942e14a0aa07ae36512888c426c681eb8155c1960a23701ff044f9482113437c3a08ef8bfb084d814387e04e0d948c21036f) (l 0x73207562d453342beeb19aa27652e0480d63e5d5175ae3d58194997c5811986fea8708115d3097e42da3a0eca520b16a498cd63e58f5680508c4d780d4631d28e62050b07438c5b294daf20b16a572318eb000392460c830442fe0e8ca296bad2e0c92e49824655c024aa09ec9a26de1e22d5c09441f652bd6a202c06a91c7cb 0x56354325d7270e40847315be1d01f0d31d61b2a4a6e0159762d25a88a290e18b558f663060394803db134a2da86b46507bed1ab7c2694d942b2ec500fd364010006a8a33bb747c0220dafba9777563541e7830294929056198789497c2f644210187ddd692d911f734948c127fe10056051e572319742a58fca8a89c55ce5699 0xd8ad9536297a4fa11bf078cb01efb1c47e0c290c631342900e1b2a318d8a4995ea6b0171b2a6c52f48c65d09f452c46fd9603c3efe0fa696129e8d97cb550b5a856365477f1647cb4f2b48b8eaa70a25612f88881d54a55a7c70680a4f34358e971f55216ea5098d629f7b05ef502f02a612b048920008e133d4dc44cca34f77 0x9f56cd5057e59dcf84d1add8a29093421d8955a7f5d528c097a28e2281d45c1a6e2a98cd9d1bc9a6415924a291a07c1285d51d02485823189b2558f2a8cee220b046311b4f2aa2703a932ecd2e2c8f95a4520dfb5a89425f0e04cac38319e04574e8a0b88815c550552f281ef9c06ccbfe234871d1803c7c95662e14f588f654 0xa80c103e745aa0f8cb26d8c0c0b495ea407963d86303c22ea0966d39a59fc9e973654e3deb58d5526532bde001022c4e6f6a918c67e1daa2d52b1a2d8419dc56432ac5aa4eb862ffc699248acfa0d545bf3cabf4b8eac6ca219cc5a9a58ac8654fe0789c17415369ec22dab3d2dc5a94a3e6d07741bd545265d9d512b097d535 0xfeac32a72133739607562d4621610d4722159762b16a4a1005270fd2da102891148e1f84fc042040271c42ec500fcf61cc318446d18549d400274b1a2eeeaa9283eb1a5d8452948e04554519de1953f8117752b1aa9aa1590bac32ac60e469ca2a1ce581d58b54254a02d5060b8a0a80f1f420f57e8a62c5aa632501f8f1f8b0 0x194019e5aa83d540212ba15318a62ef03f91c2a4ea11b3d773e29bc0ae4a62d94a6327a504b04a4e9094a00ee16aa2f555167d548b3180935df5f4aa287865006786738a88dff405426ab5f426faf0bb0a553cf80acbad403f18c25f8b55eb500811774ac38bbda82ef33ab8eab12b418cee9a2cfab01aaa6a67fbf4baa2932e 0xcfaaa6aaa2dd4a131ac569169e5a816a15e054984210b24303c3f2885ec421aa7c1f00802b2ec5da5316a802928213c9c0b48145b424710c1f84fc042040271c42ec500fce618c3c924eb6202c00018d895a0f77530f2352381119de1953f8aa2845cfab67a9faaed2dd4ac6aebe9ce53900fa80c86540309c0eac5a858e281e) (l 0xb10ce66aaec4ac8aa260154f95b053215caad3f03103052b5ea162f603ef7c5b049fd51e9cfcb9d6563145adb6a7913fdc85bb974e030d7d58b538ba6d1af287e47e4c8117a46307e4e017949828a98faad1e93ab82fa4a460bd25e518c700bca4c145449d71f5705c4ad4a55a7dc55611c550783ead8c5c34437d1c888e40ea 0x12630ffa932f46adeca516975b7542c320a99945c0c089642c1904fd69256494321b8a415a82e0422aaf29908d810133bc56136416761fa35359f9f0669df4342818da943fe040fcd8da62aa23aa463d796a8aab46ad24b4aad2ca71ec6b74ccd30b02aa88eb89299091012fc7ea31eb8a018cee4cb8656bf63941333dc0971c 0x1eb6eaea6ad8ac18b502bb0a304c342818da943fe040da0f588eb46adbaa13055518f5c519dd51550d499753d43351aad7f992b1ca67b9a6e52805595a956a65e1d59254e568258215585265d025209c6435909403a15569f0b0e22b3d68f5b0122aef8b4cd36416395c354002671b01336811c12ab5fb24aec283ef031ff16c 0x8aebac46e22dad324b06284c6c568f5265ec06f83680fdd6983f3046ac2c12a3f21846d79204183e7614df47220986d0164306d4a2a80aa12ed6992504946f5060b81f99d85d792307d095ace87615ea6b03f4e551553f98c82cda04c8fd53f5a495c44c92c82b6246d2325031b5287fc08388e19211537158024dd851c1492d 0x380064d64336175c5ce167f56414730e1062ecab242a85486045f0248c69af3c1856447c73dd7593aa4e2942a7ecc4d7a328f6919f4ad702234c0522ee899faf1c9b05866ffe031376963d00b40ac8ab23ac88a01d08a41847219aea19de2b3f2a661f515872173505a601fd220aa1846d791fab34c7614613918525ad68002a 0x44a7f04272aa7420d5d995520f6c301c6614a5281565dca60b09475844d2074029cc30830a520490e8125a081282215155207edcbe23b5469cf0615a455447e53b99603581541602c337fedd04dda58f40ad04b232d10a118069c7de8a05002448a1160fece2030294eb12d2925bdaa25151500866f5ac06b02ade4b4428460e 0x71c55a7c7251870010822594191f82c6a103ee04c861780df1097a293814b021541a365955651288e7a44ccd466066f6584d955d397ed47f09472ca0f09c44c0300435846eaa9f898a19a1695ab55214662acb0c15e374bd941601408b8994000c7b0a8cee41cdd56bf92173a564977556994cf723dcda5d9d442b16f82b2524 0x1eda08e8c337b2b2aa4a10a52707efd8e1c07feb684056a9f805b1e49525238af2c306e8ca2f650581600a5e6b13280018c67719141a8407fe7594423f0270a025d94364d13625158ee3810056448b11a93065147ede5eaf059b911afca9527eec847bc77b2b2aad5a8668664306e97b282c0291328cee1215e530e875b8b659) (l 0x5f1252b72e221cdabc0aa34223515872177505a601fe835a116485a29647500e87520d38fbd94139d2b24bbaab4ca398461c16bf8397355bc11f0a1d4fe18f4757949847f04272cb1164e1f813084216486078ee0fe9765b99c71b02fcb375711e245e38d10982ecac3a02b54fc200ac65149828888d428737d11cbc15e35abc 0x87f1cd324e7586f82b0681c8186e1087411dfa4b107c30294c25420381045fa7e0bb2840158147cb281fd94203fb060710a214a0aceb0ca2ebca20fcb8a446dd65108a413422aa7427a665925934e29bd992d0ea41de0af1aa6a2508e00745106f4102236a03082019dc4a130209892e5468a40425b621866639284e794523d5 0xa0c6001955d85403077c839baad7f9d2b24a39667b82626a3e111aa7cb78230fe5543ae5ca7f3caeaac683ae86211f8138ed0650426c682940f5db12c41ebb2bac0802b1b00d0008cccd154a17c8fe58680ac4fd360929c71367b99392b4c4985fa7e0bb2840965326a4e37c158341421c875944222aa7427a23be340561c892 0x70140013da87c52aaeb55aae42c65cb4caa0ea09711528b6033a5000b5fb2aa99c6c83973559d830ec102c88a369de36b461bbab712d3ca160165a4000caaa6669c0c1ca4426b320251330cdecb3b02058fe991140a2031b5287fc081b41317bc6658b4aeead2eb492d34b4dadc4a0b02c1a77b2da416944c5c5d4c8488097c0 0x2b64621b6746322a325e50a5a46506618cd9d1bc9a646841bc5c2a09567fe89c4baabd14c2d1952483834d5477e855b5d6f85e3d44467caacab54a1337953794c244924c53795b976c944a0e6b0ad5eb572b50ad17816e5574940418940c3f03c2711ca810187ed60060d34a52c5de5e2171552decbc6aab0b562b040c7f5810 0x8c1318fed822d6a810078702ce12b6a62f9cbb4dfc32296192a81fd70085354d976ad5b35279a92ab0a3835d51f7f7b5c4dae56c96ea5b6148f7030043580c131b47894515b48ea28bea31d88b73aef4b552bd68266ccaadaa9aa0ef8cc34ad7f9e2ee0acdad5ab7caf20a47163533dc4455eb582f22a2165d73f5249bebb6 0x528ee0b5c5be7f8cd8a915b8c9ad50783ead8c5c34437d4dc6b9426366bbd2d0cb752db0a47b84828d041e7602b4018182e7894706baa251d45020640da0c470f4db55ecb222c45048989052dc04c6b803215270c80221b556d54d5365ea82cfb59b67f7c31fb5aa0401e1c0b384ada98be72ed37f08865d450ff62975410407 0xc291ee1c023569562584d64a4307d1729c6801f9a203bf10de3fa7895e053683312947705ae2df18360591866fa9b8b5275147a0c4f0c85a907aaf65321032446cca12f840b4ec36830ec61a22b4e7787896d23a8b622dceb552bd682603bed829128625a2f52256d0b6e4327aa08ff38621838b8147880f319a9721a097c662) (l 0x7e68d9601ed407cd3a0be48c0207862b8ce2bca21a078492b36cd47c1aef7d717aba8a07ccf6a081ec3918c5410c531bc8c66ce8de4d3080f8d0330039c2bc5a10e0f1f24492b324b30926c8942ea8bc43e0e055983c2700178b0a5135b56a3834e531dda95c597caf20a61224926ab72ed9a8941cc25f099bd2dd4b6c2d5aaa 0xafb915a84131fccc9b7a137c8266818be447c201f000df5a081117baf465178efd53fd63f9ee36f426f9042001d15e32805811716a80067141dfb3859840ac19c2a57aec51d504e82b442b32ae9be9433c4d9a5260a2098f8a55c2653b403bf2a1e9320757b934c184e460316d1729c6958557948577894003c0aea29b407ee0 0x8b954cad4b308d583da1792902b88f398eae04befea722ee2ad02e6eba0a870f7851ad7e59288603f70209abb599046104fe1427f9f06441901e2d8b9a36b562d76e50807c023a02dfeb7cabc6f93f9cf2938aad0c8119f72e883d63b0101262d01e2a0ab32abc6500b22e5000ceaedeb1fabc42098af599011d904cd0317d5d 0xb340400f00318f563d7414677c36ac03320c4208a4adc6b9a37041e3326de84df2099e263d5802c6e100f800c1cf205345f0053ff6201ee15e4b683f197f41f9c7fdc318c410c66f03f8482a92a9dadc6b6a22349829a480cb93ffe09430ff999647fbc68bbfaa1639c508b8c178f518c0033ead8a817b505f6b5077da153608 0x9733515031adb8a137c46668dc1078cc9b7a137c8267898f558dd47f1d85514759928b45b558c50807c355501956073da14d17c0161345150f56253f6affac90a63a3f9c1a92b71a934a800c7ffc2d18c41ca319c0922223c119b8a84fd6850f0ca00cf9096485447dff5ab0c9b62bc7a9a2e16230518c0033ea0efa2720aee0 0x53d25c8881c0637bdc0109894d42904570a4a9b0445c802bde4d2e66b242ce63ab93c86d7575168a92ad0b7f284c7016b25ad579550e082004004765f59bcbe94d2f1e00b0982513905422d82b38b45ad5818d6080dd7b022054b911038040cd116aee083c664209a0a63d5802c6e04a9216000c4e0cd8292b19abde2a2e3526 0x73a8ec040801c2d04604173fbf552864006e6ba3288c18ee84feab50b0319c0922223c119b8a84fd6950f0ca00cf90d6495081e0641eb0928b470c88a9572257f7da255416574d029caad0a966ac98a472c0211c08bb92c25225143ee881b2119242fb818de2f14108084d429045701d080386e2c5c3b06398100486c145c744 0xad68af11cda355ad6b85168aaad6aa68b824233699e27a94409ad055929e40836589eef578c06aa1a53155c145966132b07b5ab46b5c2b88eee28bebccaa8e8dd42d2060c7b3fbe99a2cc0d613049b4465420d9627788e6d12a98aae13328b3205984cac1edcae23b46a09c640971d5c221c3de146b5fe88be12d552351cee8a))
(n (l 0xe4b4b972bd4a107c2300259e7c0e8ae0a2c10064168ee2aaaa1216b517d6b55ae141850ce06b7d60170f015402e0fd00808c644a4a899b494b91165372143a342aae0a94fd6804c109c108c19a00f0a4b34016711f78568d68e58c812ecfab8e9ea5083e4b911213770d55255516a65cd9446652863ba13fdc93d4bac2b54b77 0x1461482860528a51c407fb4dca15ba84af502158997c08acac32b992c8eb17a8648307649d1510f7518da80ca8154310cccb752b58a63a0bd4b312e2a7d4180180202430850ffcc4b342dd6adbad3cb311b8c62ac010c6166750c018006778a283c58a2401f5d91c84e2adb2f10bc52807255e05796504e538baa58018e439 0xee6a205a9d406082b38abe4f580c286161c597d4065b5e88862f9ad51d5181403c42f3aa09e96baf2cf6b662245a914828c18e464b0b2860a1d71e5a4d773518018956b311a590ba8a1b82b8bd75e492b8eae42b47a864806388c0889cc6b2e2d45c0160bfe3e8460a1abd4490806d2da8c52a7fb9a8696a15a4bd49dd67250c 0x232a0a736f4ac425b53475d8bd453d56658994e62a29005972ad550d122631f5149b93215c9d742c5ab14018e92e658c018c8d70850ffc96ac527c568b03192aba0ac62d2e5ab9aa3ebe4aaf960326e5d71c6aa11e04003f1990403ef6b881436d925fc82e78b91b0d22b5b2858a0d6b657d12da2c1292bff124380d016f29af 0x4b97ab6c0cd0a45adc6f50c87c20f903d33fbf8567d61e3155033f6f524c73249e695b1546a37094b345e4c4babd95e82c468ee5a0499173fe017a55ea67274e2a59857d2d67512bd294c3423c58728bd4a9a299550cdaf52c0d72e86d22ddc88ba0009aa5833f5792450321e5e72b89ac88e0c48ad628b6965582d5013bfe20 0xa7409cc322cdcbb508786ea87a016ae2f2a5d3019a148b5b9e5914b1450876b89425fc401933a55e9bc2d5ea452190e1e5c641a5e198c4183a8980c9872c74a10dc643c70b4bab6798ac98dd90f4e31fc4513c09846fc3257aa150f2023e01b8037a8f0c69421983d43d314591015375410bdba29793dca452930a6f8168f265 0x36798a8c7f4980a8f6a823fda2f958a4ca97b557b571e547880dc8cfeee94af4066663e4c21c87aff2568e237f07aeeea604151ed5ca945229caa57f92ad426e5c4143c021788a415021f8797ca972f56d82916b7117e1466f4d518fb4080bd8f2ea44056709ebacd34450645802a72df8bd056d1e5d4a47cbe8521142eb879d 0xad48f730d83dc16335b8d7155e117a2e2bcf4a03023160b122d1983f16f499a5a93295cc56d00580a9bc2c986a21926bccbc7c694838891885416af531080edbd2de519822d1f88c0652b98a854808324c6a2c69483bcc3d462378522025fdbd46a124e1e1c457d152e083f0d890a2d0ba628c83198c1d48a5872c74b1c28c8f) (l 0x14a190d2656ad7a9ee85b54025355a366001845cb17ac6ca61b07c32cfab9aae5cb96acacb30a95d4221829f13193a860b0b30dd203a0c994301eeb015130960507c40a73e24a190780b00f1724be1d8bb2aea2b58a1912a43ea0c10238b1f086603260256e80c92e36ae803d4e42910d3a40869894180c9739ca80fce5aea08 0x6242025a49d92184887a62b1c5ea56395548caa5a30ca83a78c52dd5ea326c011675c0167c501828ad02ac10c12e2a2140c6b8060062cad731551804339503010adae24350200c12c520b95ae62ac10060045caa7f2d1e339f717aa20fd1a9a2fafaa87cd299ee0efd64a11d6cbd7a82647bcc7382b88e812fc409768c3eba06 0xcf596868b9e79a5e6d446fd7d543bebc615e333dc1548c143b9a8c5544bab8c037118462953f443d038b0435a9c3093140127758e549973a366e00312097ae9eb012caeb8e2f52b39a246d5660438d9558558a94120a15bd62f5a89182eacea4371f43a6e005a49821f91c88445362a39e8c1024acda9bda8c52a7f8b25251ff 0xab3a90dc7d08c2a24603a95d5cac5615025b6a248701bda96d2a7ee9ce81692b2b620e44e005a49821f91c8844516fcd8ba968e7e2c94947fdc04a24292764d455074296e184c32d5eb062a21fd4ac72b002e00aa93d552d52e2a2140c6b8031662aa3008672a060215b5c010a7952c662a03172a9f8308bd592c1e8d473cf95 0x2b24060380cc6f554507cf9731554860083701adecec9452844702c9c82008d251671c0cadd510fe6541dfa8d794511bf5f533dc155080e3b9aa897571806e230a89182eae562b0bb5124380ded4b6953f443f16204235532233702413150b24bd7a958096395871398daacc086898d96385561562a50481c56f58bd6a2460b 0x4f395345cb3ce157454cb52a998195659146519b8366f51aaf3650a8b7aab2ad62b014084ecdfd6fc82a1e4cbd5b60a46e5c0c18465386518cc3679b2854afd75c211e68bed59ccdf52a28c82863d716286db24bf855d216ca5265c33cc574a570f2e0d40a3cd26f8b365518327c7cacbd6575148f927a5958e4a8b149970214 0x65425fa6065649a788916c4cbd5f253b97b0c54112cd42be4b97adec69938aa9e3621dc499111b3f5cee24ca244112dc02083c8a5ec3cb2ebc65425f5b174f5839508f54d6b45fd93b37f5bf20a87932f56d82900c10286538cc34cb2f5cd944d982a57eaac2eb8b50847d44a7322f58c177d4a8a320a1d6caa97810d0d6ca50 0x412f4cdc8412fb46b62847bb6d73157cb0193d2eb80e9e2f53215b2aa5fa7ae86a8478102cf395ce157454cb52a96473e154d1719563307e25915b860cb2e5cd95aad0279ea05474f7d4a8a3215b2a045bd5ac4b6ad80bd81b66eea604151f25cbd45279cb4600c079b8bbefc5eaab68f2ea523e5f53020302934c1143cb2ebc) (l 0x1450f855e65552f3c8d4193654e00ab6a9a4195ecb540c0dc85265eb9b2caeacb2944063baa4934832bd96a8181b90a4cbd736595d58a510a061a2c52662aa31d951f5cc8286a97ec4cb54ee1a4cd94c55be295d5a45315403f018eeaa407294c482278ee019bd8994ab4ead1798a824e773624c4b29569d772662a62a80c775 0x1cb062f52b3127211dc480e52989044f1dc0336d1612bc658453218fb132955b174e5dc849cc54a3fb0082e81ccb35b560e5d057475801553802810a2140c3458a4cc55463b2b532b72e6108f76dae62af960327a5d701d3c5ea847964d33203975b29a2e19bb4b98aaa569d841b661406b7b28a5059145e6ca151d75320887b 0x35145ab172bf541cb79e80c58ce29308b6ad517fee52ef82eb097c51deb6a31131fb16d55bd57a568b5b2d6eb98ac6cae1e5c04c6a594bd72c70a147f28a0c6cd07d75770511bdf40cbb6f6872b7ac5ea22240a6196e565422ba56695884b6a0cb30447221e83ae0531495d483b5a8e542c1a6296f436194c82875b2d5eb602c 0xad92ee4cc541271477adaa40361662a8ea948eea821f0c61251311c2a11ebf25d0b7adb5eaca59fec30d6d508e0e5d0574753ad704864f2276692295cd969a56b91f2b73fce6344b2a4532030725cc577c0600836c2ada766043a356af58d9774530eb658e1799554bcf2583402e08ca65caf92c5cb7c392be83b041cb173994 0xc56a311315a2ae86c959c55891cf8d963555e56385dc1442d9a866cd2e8798ad0070c131a889cbebb182eb9050a3c46f30c2360c580cb70cb30e7814811094e495d6c020570879728d534e365619742eb25320a1d6cb57a8e5c1ab072a5eb062f52b962f603499b299498d4aeab826c14a2eea80c480330c32fc03ac653b0650 0x21829f13194a860b0b30ddc84e832950c1d030354b1e728a0f88222d4e7c514320828781a2f4e2830c4f2b5cc57ad50c8ccb02dfd2284be0c0675cad40200cb9d703507a67f7cd31201e00cf9b943c5ca2819f225e0efad8ba822f58c163758d95e3249c0d5c22f32a01ff5ea65352680b41930663bd85505dca5df0f92a4649 0x4134e2e62a951b055b5552532254d706ae028aecb2a2c628190233f29a2e1912181a80c04bc18736a85032254480e826158815df13011efb9515f7eb289ffd42d38a0c1a2f2b5cc552a360ab6af08b1f58cd4c552e7c3d532254d706ae02d7ea9200b6cb2a2c628110c9ba2cfca68b80c04bdd42147e552a0d896d540b696542 0x985187f8815dfd4fa653515ff5361546ad9ac24aba00cf130b7aadaa901d02063445b505b1492016095afdf35d1aeaebca756fac5345ce9d878b94578f295dc9beab8ae062cc56235149322e112a6b1f55ab6333ce078645490193348a817cf9fdf04584b2f10abd0a2eea80cea5412fcfd773ad176d5750851f954a83625b5) (l 0x6b86ad9cb652ae0b682beeb6904c46f8bd5004c32c6cb972d35b557b152c0350ea4621f7441c5aa117cda2c9816d5005e8f92bbab5a28988bd56f5d4561255b17a9587d616a693a0658a7ba0c8cda6a14b0360b117a1d0077540397ae6cb98acfcbc3acaeae1ad8a8522d520db45310190a34a8e8343480d9adb69cb4e81203a 0x556d6b150806111523d64604980736759d577c48c7d96ad50095fa58216ea5c355ea56728cabbd5e09731519a6a45503d80bf40ee113c82b6286472550398b3f40de40d62294bca0551088fbb8171b3156b7160042766feb7e4db0527c5b9703061e156c05968a8a98e035711cf22c59275fae14b67abbca819c7efa04bda2f6 0x79642557f1f0c872f01d7824690eb591ae64bc3a830ec80130a563544832801550439cc6149605109564af510419845132687fc08033b021522824e6f00c01061165c4dd048019e0c0dd51b2820128041c9540fe553f855b620d504574ac1096d438d23fcdd43003e848764a416755443c0447ab1e2ef4b5aa986ef2b1450c04 0x874801f1e98b2ef287213bc4087a1e5c88c8d425fba16d5505136cf000c3c35b89e04c237e19020b9fdf34cf23c07e55afd92d22208b474b116618c8a00c18b094b0b1bfa9d8d9efca5a0e78a56d80c00c010209baa3a50408025c9a7bea545190711dc3025c04482b202efca493e5c04c6a5a8bdc2a18a042851f59a9278e5e 0xab5fd44abd2df5e216be5b05462787a07aa44646b00a84c18828a6e0c470f4db5488c8d6f15b88984f0260d33c8f01f941df412e5afc734dc252d226a05b83225a028873150180188054e601054519050c58310aa97c74a0810041917a56417265b556d85b696dc5b757175ef57be54392093208f0f4e1616bdb671021e98f2 0x289814aeebada914058828d32a930fe2e38ad1aae63d22e5f616315cb547a43caadf845f4caa4c3f8a7eb864413e1050f0d254d17bb858222f43a000ba3291a2c38a2da5c1160038652bc5bf568026b22b660798efd83735148985dd75b5ec0db00c4c0a654fe2eeaa26104d976500b020d1ed0a59e96a68bcc7522b88fcd2d8 0x5eb83d231594f395045ed07a5f80bb8d9ac45d003151dcf00bb29d7ba61b123b5059d62bf8b3020311dad30d954ee18ab62362bbaabf8b7b1765231127b82fec423e65459e96a2278cd702c34b5d948c56129855a8f6fd317b0f2cbaf235097fb0580bb93875ee95c475e56ac467fb6c05de28e4602cdf0fe2e38b29b38c4034 0x8e60235b5859010a2966150582430d5795402018c514b884864ca6f008534a0e3820e156d8ad4084bfadcd5ad544a6288083cab4d282c0c0243b2528a71d72a61a21ef12b1400fcdc1e7b3aed0a68befcb3183bf5e2846a1cf4bb62cf2ae23806042ad7e862924fdcaf76b32a1e8829c5d791a858085e08be095c164987f171c) (l 0x5e5b5cbf3e0d13415e04b63daed046a4156f5952043f1860120c736c502bc9291abb47ac0c12ea8dc9394caf645108901312c0b813435b2c6019b6db1262f66b2183ebab50bde664e205079c15baf8326bd3943039ab27aa0833de76531ddf201c32b0614ac6f5f815a1a21ef12b141b5007e47289403b711a37e6e2cc0874ba 0xe06d566043a5d75550cbc4ac51e3e017a5508c673134c8c10800e20bb20b70a4a6343da3ad4c68d239c9cd4247913b82d7e34166363e53a054fadc39857b411a8ca0ceb7ac19ce19c6030b66daf4212da891fd34bf182c0c02423958e940fd8202357aced1520ca6caa118ce62699180430800e211f05afc61804831c19be07d 0xa7ac19d619ce19c64b920c735e8425b5123f0c11d281fb04046aed1eb2a4194d9542319cc4d32300861001c423e0b50c01d5cc71b2f8344d06188d5eb3b45480c0370201a4e532bd194424d663bbe40386560c2958debcc6887fc6241605ad95c40cef088a056306d80bdc8e5128076e2346fc7339082fc21f9e6396c07f6f06 0x446a9b8d11e6519ee0c1c2adb106a822ba56084b6a1c691fd72b492945ec861a24ef2aeeaa0c0163e6f12bc6ac524058eb50dc470350cf34bcaf0aef88d2528a0b206061ace568b54ce61590140370880890577e50214d9728d5248b2644f12890c3544c115adc0c8119cfefa44035474a020a320adc030c231902c3b411a8c 0x912ea8cf7344235416a6fa1fd0c333e40c0f2ad546bd20d3225f27283dbd9d7485345c67f8167c6f12a0ea724f4bc20580461107d2dbb0d1e1657115cad0ea1205e6cea68bc18aa5766a1cbe4c5ecd42f7021403fb3021d2eb94af0883d4a9200b68b1e25060b70c3190c18b0b5033ec833cb92fd8ae55d156414ee20cb0fe94 0x5c4f3abc4b16acc887a2a49a0522b41b6131151544101c69a8bd34aa8dba2c181b2a8fbe0ba0f1314fe0f3ac76b4c008166e2381a976568f8641d7955af4cc17705021403ff8542e70c83c3685d2d7495af94d17b096a455afea25e216c05b0548e4f22cbcb31a04f84b05a890b19ff29d0eae1cc2b0b2d72a122d34835c472a 0xf12fb35458d2ab140bde464b2aac1be5df0502ce484b43171351f7c3c4652345871465f810f8de58254ca468b0e28cc31b087bf038652bc5bf568026b22b660798efd83735948f3a994b7d7600391c2b7cafba458502ce4629ca07df5f96c0b0c2cc7a8ab88f5f2898d6d408500fd77502140216517a08d69855d02409654c28 0x5b4b82a00f3aee6ba1b74ae1cc2a901d04c2a594e8310412aa10bd589a875e3429359c82c1273437406f2c12a3dba18b89a9d3b31fc3379d638520c6853106522a01c8e155456fa7dd68584080e194b59728c788d7c548855544101da009acc77458d2ab14715df3f8d7a284eb0336c7629c86894b062090c1df310aa2a2b0c) (l 0x41e614b6f20ec449a0ef3c3e8478057a28441d641ce55151ca3d033cb9408d857fd9a85eed9ab4ab7c116314af97135035010a01fa40052e989044f1dc08a6431d071969f3af7b13f620df17a920412ae803c4e27a84eb80ffca738bc1e98e2c5ebbaac78bb914ac33cd55e75af97875c4d40851f5d7956354a33291a2c38bd8 0x6d506366079bca19a0a20a06280cb222cf5d3140b5aa54764842cee0815220681a6741500b41726d161e3d4ae8aee480a5c3941c090eb940953b8841db13f61a4a0062adf16eab1e2c5e8c359d2e72ae1cc2aaa242068a83d0139a2f58ed7caf8451e2e52aa9241fe199e703d07d907bbf818cfb2ac868662528ee0b5c5beaa2 0xde118b094d430536b88a8d0b3ec0c0cfae22b33a9b2efb1454843ce212c0a0efb14548e2d8bb2d0e5e11bd9fa80a70d073ec67d5ea50188104bdf3088c48622ddb38e5a166c1f44a12aa98af3ab88e39bc7d42e58aea33f5019c3a137da805c85a1c631ecfefdf045865af50b9628fbf95a9a2e35003f1d5ca67bc28d6bf249f 0xd5aa202e7eb7ba878231b2524da45a3d45a518af52a0aea3006025ed41d4080b9fa8b4a315ea50180978d1343c7d8a2a4716c5d9686859f633eae212c0a0f33a875e230239a13f0c0846d9fae86b7ba118029c341cfb19f57a9502e1ba8c0180979d5b1b8618ec64ec2d10f422e44bc23f6068784df3ab42267412e03c5d12a9 0x6cf884d5205509ffae295fc52e2540c443ed85e9d428f0c82d00340344597879068db8856822a50d1733eaa2aa18e96847c59b0612aa98bd3ab88e098fbfd129a2e0333f5111060fb0240239891f5bf611dc9722214c5d54621c6bead16bafaba8e1d09bed402e50f0300473123e11dc2312c348bd701ff874f52bdaa221f892 0x4451e879024d82451d92cfcb547a07a8515b4450a8d9c880e93f7f012bd8a256f72ba6bc128dea74509fda871683c70e84df770233c347dbca331d1cce88151233d5d117c85048787b14aa70e84df74d75e5cb57ae0f5ba0e2f5160e1b85cb7250f23d501d6ad5b494465a09091868d8cc4bcd114f2049b0a8106c27fe88a54a 0x89ebf28b43780806918465a3d6655ef556e5a8a2c046166f8a82eb1528e60d172860cfc317874190b9b40aa57c44e2904aa31028fa1869ba5c0c1b871b275ba82671ae1bbe08b392500fd10f1cb40c7dfe794d175d56222bce3132e7148e35f568b540e7ea99b8609899b08f61186933b5d117a0364ad22d1eb32a99899d6f2b 0x20a18eb2b3eb9fab86849cfb253547107f767ea0bac02dcd02fd8a18eb2bd4a097da890d00b70cfb568938ffb054a7595f150eb047ecb4f988594710aa18c879d462427ece5700fc3a2dc16023023b9945120ca00cf2cdc3f888246d09f88caaeb8c41b871b2612aa98a266fa2504de6507d59894142f7ebd510f40d5e04170) (l 0x55894f479aba002307a166663754347c4524256921441d8fb71a4e6cf44504e5aab8ee82cd14d42b506c968005ca1e3076821e5d6954afcfd5c303167ead40065f032d46a007e12aa98b7a2dc6a2c4c6cedfcf5d0397d8a8fbfd3af16bb9f18bbda8eae1917d539545a3b8d357515b096c55b195755af54a6048010119c2d0de 0x276553d7a118b32508fe80163351183d21e36eb0f287452beb75878d43fc66ea062dc99fabd6a6933b508f6d117a0364b32aee4b8b5fe08a2784799eaf90b96aa137213305c8765c1068193215173d9efee9a844b55a8f6f08fe801411f34bb61428f0866c9d72d50a8231ce9af00906f08fe8014764b96e4d522884bc236dbb 0xc818a643e9b0a553d3e0acccd7345d517735019ce2807e296e92baaae8aba8a39f5ebdca920e0a2e94dd90d9e84fc077a1c88f5aa0cd409a9640a8bbada4ba129808d541257c99056808a900a5554b02e2e86a032855a49450fead4121e17401eb64ada6a0c0aa57355df5320f728548c540e513de2d573d62c506d654ff0d54 0xf604830303e9aa03e4f5abcaaca2964b095f450a8bca8d2b382f6a28a43c0c77355757c81ec09061c07d35407c9eb57955945059584afa28549a10d2b382f6a28a42c15d357954164fa2cd0acf56516c2593156ea216850c4ea960a1f274d5eb57954164fa2cd0ad55ae1508f8cd7735d695c370f031a15593d7d510f52bc546 0x773ebd71772a067f0698a0d3b3dea243195019a02e72a9922a5d1d546216a9829f52887d0332d143300f7ac6ea34dca1e3c6283eff74a2178d4af03539e86a0e7dcaf36bcd2807f902c36afa2a1473468d55992397fb374d4699808fe19075ee60697add57d17545fab85669e60a067d35a6405fe8a95a74b9edaba82ababe40 0x5b055ea57997b455f8b927955556e2586d41ad9d3e01c8142a65ebc621a66023c781e4e19075e11b815cc0d2f3cab6eacdaa0fef445cd973954c9152ae7b72e98a699b549554fa8454304826121d5e2a66099f4d1143336aa66113200923ff4453e936a865004e4110fee9473265f735f3954af5cc42fa2ea8bf570acd3cc154 0x300b1f2b86ad0137ed41219ed9434556d463d128041b54456a552891eaa603a175c03169aaa337300beab1ea8d372878f18a0fbee7a1a8f1f6aa19aab4a29e8541a520b108e163c500964325565443dfa92473751a5a80c3a1524bd9a830b1b2da4b6ba9ec7384821d93068631a0246428ea91a50bd4920b290282e3186315f5 0xc6a247dd04d07a581a965cb100853d32aa58da15a1f5817c6508158466ab201e31a80faccca182a952880f28d470249896be54b1a8280c0497c26e3ea05143d1e786afc2a66f835438c86770af18d40757825f6a8d4347ea75a0036a595b456bd4e047ebdd15a051ee9671ef6beb286aa34fc852c661b3d4d42a1646e05223a1) (l 0x97a15702647b8450a9b38521f634bb043c019e353c0c11e125f04bb12f7abbe2bc7ddae84b29add8ee14b9f58c4206a1a9cc28e7e3aac4a69ea1797508974a50c0652c99740258141c7dd846f6a8a123d34a71d553403012fb75770aa5a598122d816016ef863c459de2e82a3500d5d3a824215c81616b310c77107526850c1 0xe69c0ce25774f216ef504c2359a9048f68aa356ce42805bbe08b1fd512193a80cd3d5cb59008551034d50c193a825206400b13248c3fca16c15d5546abb202969c8459052e63002825e01e65542c414b1f0167d508860a7f2010aa2069aa1806a9b275eb1412857d942d82a192eaaa856c4120336687c2e080a8d464b806400a 0x91341f62aebca79024daccb792accf1809f82a201ec54390d6311ea1a51d133882a43ca01d2166b594021d8b204bfba23316908b15ec5cc542a0074859ad650979074b3b590000fddca7900b5ab2eb6a8f1655dfd425599d3388ec4bea045cfd70d509141e5b116e95048357caaa1d15dabc426a815223aa2a3cdf55630e2b8a 0xef9782542de01ff533b36503ee7b2ada2aba02e6c4b67aa67885f057d951cc2850a8124dafadecdd90f4e4513c3671029143cb81d7425c41425f6101510b5b5f54f0d9c40ab96591b8026d07c5cb99ac0ea859c4534a4d0b35a52d30897967ab20001f06179a84eb35a113e190e1e5ccc4bccd14ea308330858cd4172c403702 0x495da57885109452c06762a14a807fcf2bd4af32bd2a79d36bcfa8e6483ad2aa170f12b96a860d4d4914b310c772d51c3a8647860e35123ee82683c6a58402e5c58e90320058992461fdd80612ca86063810a9b1123e51443c0c5adaa8c188d4f024479352091ed2d46ad9ce500b77c11600c519aaa81abae52e5f9e5f0d5685 0xbf4bc62aa703133ba2816910f18cb757a142a412a8964f10a212852aa578a81adee3d09be200824344c355c5921500f8dc72137d11f150ba6f8f426f90484069694747a05471c84df4ab447ef863c1083eff1e88242034b4a3a3d1c72447fe950f1a2a819e0911e490a35adb20543654af1050d67345edb2baaa9f0201f0d217 0xbbd73550a90312b423cd167b12b6c2db2ad8ad16a67a824449da3485dc1f27a151e412b002bf4be4291eea9a6442502d704a14aa21fc7ac202018c4aebc72447c1207c9e85bcd412a1731250d9668bd0b9912fc2b34c3c68abe72852a067ae6591fa56395a20c1ce5aaa3b2b2867ad16a091964d8afc4b65588540b48bfcb002 0x610b9adaeb8a09ec6ae184875a4b682df4a6938f88a14aa95ff12c20203937a174e0e7b9ca54b932c80d2854825429513ddfa5bc963f5f8b101f128b3c824a3a8c16225c4973556816095bf16575a5a1053a4b750f93d0b04ac00be4291ee8f18c710a297b9a973f2d2ac726082c1f787a742f6c754e6305f8b4780906b99b8f))
(n (l 0xac2b9eb103c6024be1371f562a23f03aa3c0b9ae2eb4bb0ad54bd92b87412fb8a35dc150401646e1792a54aec5ad2e9aa09088674d50618403e579a825712542fec2b34cfafe3d1540cf96945220a74f8ea09deabcfaae7cf2852a1478c4f3a6d473265c81434fc6635a50608cfec2a1228542c85223a131cb51add2a28acb4a 0xf1176deaa975da18b09db09765fef895ce542a5021ce64a9f14bc72daaa21ab64b012b3ab9059b2880349ac2b9eb103c644424ba6c448f9c7c42fc6a887824479ad2ec2bd92d04a121c017c14402dab35a6e0861c860c952d6975f5d35412110ccb4a2904c6a5eabcfa8e6ba02950a3c2e6ccbb1ada4b682b3ab9059b2880349 0xbb0a9f0201f003d5ac5beb0655eb5433e063f465029d1e96af1e98b94aed8bc5abd8a162807ef42bd2be0abe78c53ce9e5b5d42326220520b67163abbc0248c9424db3750b0b9206088ab5abc42b55b148aeda09ea0936e537243363b76e323d835ecc91fc5d5121971768404864dc4af58ba22854aadf91290c7864f7fd66d5 0x179057b174a5f8142c5719c422aca6f4880e64a9fdc6490c2f01be210f416496c55abc1226c070e508360d1628843d05921913b4aa6a7f13d2cd8261371ea52cb1012d8ae2b9bc0b835fd4ea6e10f4ae339fc261084fb14b247a0984009e95b03f85353b4b6716a715156c51286f2c30256ac2d0a57ec81ace68bfb9522f6c2f 0x7b16e5321aa20192829b84361dd1a84c3203ca86100abd6b8208f7025fd0599869e90aba3dc5033e425da162552c901c66b1c1fc5129ab0b4358b7fae00a642c4c093e55d02cb08007ad41df898000c8517004adb8243c9404b8cfe868d9c2128466c226ac3185a1aa56b14c84cc6e869819e323dc552bc52c7a564f8b524bdb 0x8a8a110b4164b081d15e4cc34d942e8f7174a5f81603033c64716bc8288aa162a95eb62c66b1c10d99414dc289578c46006c58c8164d1d425f3d8120daa28955b844f1ff5bfd48f7e8d64c442a86bd823bc466b6933859c104c7ad41dfef119ac42b6924c105c707ad7040f2a18402af5ae0823dc09790e8ca86ac869ce32278 0x7972670a3184273f8b382098001eb574503bf340939754545a0efe0442d01d2ff5c0546c99727789755bf519a8d8f0a8b1c02139574127cfe2da4058001eb5025e4244a2e96dc864f5414dc90db81bb9c64ff29ec9b50b8d450b3f01298a4fa2ba2b3b52e9430000f5ab7e80973f9f62d4e8f40fa96af3d123a928fb9109f2ea 0xfa910fb6809063717c003d6ada2812e171a35318af26621c71a6ca34855d1c5a925ed8bd12f20af62fb8ba52fc0a6fed39fe1942c5033c6cda4a4365d3faab08c0519abb4b67231589557247032100a9128625a8053d8169da8a6293e8b61025f8054894870c86fc743a1bb03771389fc5ced48f70250d937786fd466b6906c) (l 0x25d500bf8b79ade8b690160c65d28007ad78b5e41409716761b3ea5921d3076a873c0832807ea0616420bd395b04396100b7287fb2cb040df2851344d395b0100faa064e5b971c07fb2cb250df28513443d08878fa812ffa93c81148f7e8d5d1464218402ace223df1d56c3080800612eadb0c20202c6553a41bcfe128fb14f4 0x73254e2555c90304556d170150b1510f7ad7080da3080e4c1869c97540351b48130003a2863e2d79056d1701519dc13a97402912a01543ae1454e65360ba107b415cbc4ff2b7ca14487393c8095ff52e1fa358b04e2099022bf8be5af16a497b62bd8ba52fc0bc32e76b7f2b68b80a858a47b85c68d6ff5c20368c20393061a7 0xeac9c879053cea35b7147221dd938a3f5060bc1a1a7662806a0bd74c5ebd40218048999a80448264b090b95ad5288dd04805aa7502518b2e3355a9024b12aa96a240daf4be8ec6502c8643475e8942c5097c404d8a6f0102c69b233544036ace4a0493faab0a4a4a6a8cd63151b4e21bc6cd841f8e03aa1010d9f716bd72ab7e 0x8618a812fab2ab5060776fba400b432d8046c28e251cc2efb82d7760c0e45431500fe0f5a884974d8891f38feb51f7e8a5da8111c18aa21f6face292301a1df21db2b4a7d345f61ad44aa183bfd4a8db712a95a416a0b312a18cefbb0fd436cde4356094b7d603a856c3d4aa660b201504e025e455730c548f70c8c852bcdc0f 0x5a416a0b14354bc63ed57b7519de2a5e311801b163205934c50c5425f098361c0daa6bd3d4fafb258b0350c02442c8878c21ffaaa110c9a7a6aaf1b5d018a819edc281546d9b76408a913f5180058114ce01504e0250c548f7d5973ae475e2d460daa9fb6ab62aad3055f917c81fa84a6ecb7d671501d42b6182d7b35629c8aa 0xdd41f429289c92facaa97dbca4918898ab9acc402093cea55e4d433543ce548171725748ca82c3d4b3f5d297f28368735161b8600ae62fd507f77c2d14bd92ea6a601220f025541ea6928a5af155a286a97b860982d4c024400f6ea01fdfcb1c2835b3a7dd239a195370bf568a504b98cf56f8582d4c02441e0160160db712a9 0xe541421eb5b84187f03c2b2a34548f555579f1afcea1c2cfca2bd5d4375095e2f504ab468b170045702d96bda2867f0ac909cd748a1b2b80b74aa5c72ba25672447253540ca129c2021912201b89b012728ae2f8dbb3f0afeaeeca293e702af26a1a2ea2bdaac485b8e823a8200de020085024717c02354addae70b331940909 0xbf42a46833bbcac31ac46eb4c2c5c811b6000045a45bb55502d5f79ac9aa19fd0bf22ce6a48686b75af4ea0197fe79bbcac31ac348a12bdf7025590f780dfcb108bf17004570ad9cbdba8661e33d5445c3b4a82405f42cfabafafc8ad4ac90d0d6eb5bb56ee5bcd5c45de1780536fee3e6141df0237f1ac907114ac5715fb250) (l 0xc1fc08005022c02097f4564d381ee370c0c5de1918578216fe45d597e852a95d46aea0001c76dd5b558d56e757c94437c14efde064aace6a665e554e3d89febcec0968d7faaa883e39636fd1d73228071b256553820c844d0a87cc0171569c14069543c72284dfb71baa828a8565a5a70015581171b0d35e825f918579f22eac 0x53008d95a403a6c0e3ad38bf9934e12cc49200840e59ada876a492b8d040e581d2a1fb2b2b575a7012a231f72cb4bd4ae80ba1ad34a12dd2d6e2a80e86e186e7810da08f0af6461b55d59500616b86ac86012d1faa695c55c390b884c260246e5afa00e9644ad2081b81440007156fa0dc721f747ea9a5fce9a5096646d1248b 0xf51693e0ccb058852aac009fd2897e12fcb4fcdabe1a0de12ec3bec1bf6e94cd5210e37beeb6f25c59694826d679dc6bd6e1eb6b1d29dfb523cddd84aad3041e13fe0b510df55c0c44189a543fe3337d8a87ca04bc6ca9c046016c179d5edd442e4adf4a1616b45d73a282560e58082d12305152acd8a41cbcae4287aa2f2339 0xecccc2b6b9240508e2d8854408935422a7c1072889eb831247c8e602430247366ab002220b2fe8f63e00b00b3782ac1150e87c0111bbe28025bd16a656918469243088b54376c09501c92c693f06eb8924881c10396007ee52b2c238630b54374da9a801d18d04553f023072889e10224904b3040e5822a0e3600dd10181f3a9 0xa8d7966d5ee541c77cccf5210e378c402e3c57dd74d40ffad0bb97038356a5536b5afdc8571d49a728cf4ae5ade8b7c2807ba7021938b77a99ead38d904799101402016499e57224623f5c9a7294f3210d1ad4ff226d5171db123c395782790984c87960c5b4c10784ff82d523441e4c9419ec8394c150b00b1562f5bfe96a65 0x3eb81beeb00a8d06cb7cf4d40ffad0113c0318a2172acaad66f5210e37b90ab5fb98bb028bd3504bc327c2b81892f29f0bd229f2ae3283488c0348e6d5c98f4ab014a60b08e3e01150e8080752265f1251bce77dc4670e103e73e0012e27104bb4e844261bc6d6964259154c2d364096f148c04a802f0b845fdea58afeaafcab 0x594628a8a3d7615f354415d797f555580029a0dcb60c230af1595533304b8bc11c95aa16b82f0bb9512df6c70071966c528516a94018cc6811aa98102c040278de73bef8928ccff1402ab35e5588fc2beeb772e07dca8d07cf4d40ffad035fcc616a86e9b535018d04553f043892cb8a01558502a85f0d10db5e501ce1df619f 0x4450a1bbe168015b13a8a255700460552f041a211b40a01b4f3fa88cf39c08ba0a8eaee92e553158a6e7aee796524bb229f00802229080394d073c33141284e0a60265842007ba707c0207044cccf461e3d423d4884a31cdf716445e012c15b83c3d2a8459f149974446098e448421c6f443ee513a498ac1404c33f47355cc5e) (l 0xb32a9c870911891174e501fc28700fe06518d86a47d66b022c0ea8914ed311777b2887ca2ba4b1b2a7067a28d423bed7a26d623aed01bde8d1e1e0ca68373cacaa884236804634787982a4018e501c55c97454465a208908476cab92b2bb6024bc40638deb082eada0e11adb8d1232f0c143e00696e1d0511579440a3ee2b496 0x55e5888dcb40b3773955a781946267f884151b32ecea786f60401ec03f7091188557195080a102679700989b011ce387990868d6a7b9812fcb4fcecb30a9c87d16445709223303c2304925ef6736fd35445ebd57033013feb31ad04b002ccabb3af2c77dcf3210d18345085c291c4456444e7712d5ee2a8d0e517aae07412c00 0x56065f095ce518807b33ff655fed67c410a121fa0446f99d4524908c96ac201f0a556925a517a85391a72800b1181be6821442fd022ea29248464100f852ab492f283912228285697288a145005a0656c47eb9068846d02803ab887a55a68619f04a3142984e088ecc571a1d2483795ea08514ba8a4921190403e14aaf28c4f6 0x818f342a879e514db75f4b6aa0196d7a35bf15ba5bfd66b508894b34abdcac31ac6d0b94a81d6085121448505f60c935ba72d2448e9cc022e2de1ca81341291883d61f585549e44eb8caf04a6d6065ea144850cea0a347878313802fb48ca5a5398045c027822243000d447eb700a2af5191ede1caa8252310fac2aa4f2275c6 0xd5e814536e5443f9131663575172c9760d0810a027c59d50dff08e99e56dd6335bf572158155bb5c0166c5fcd75309a6087c4b59cd45ccb92b0e242df562e4ceaa257041e894cea211d464abb06fd996f01997218bde0577d5d350cae40b0228f491278126a82e0619c59a5412f4496e4b51ddb4437dc573926db2a25cf0bd72 0xa1e0a0703b2c46df88bee1ae20bd12d6ea01f6be51597b25705683541832a44839c32a580180a1c35732c22b462c62a0d3105c9975b53b2448362b86887585288e870195775390543c827acfeb0220c58b54e7deb6a13509ae9d93d8e2d7975508896ca9db0721d44f1aeacaa81b7508dfcade2826482465d5e956c30abc0566 0x255133812fc4bd0170b5c3967c5b0e7a5c2d387ea47e26bd2a978f5f29b5f5aa29b8ca89031459505167adb8b3ba0517d2a588c9c5abc6033a45fcd402b9e06b6028b0a28380c85d7df544c64482815344be119df1c6589570b506982ab4ea4d2050071e152fdc885040847847ba897180b0540a9780424d84db025e3e8c5ad8 0xac1d74b522bf41507c2a658616be388d614fe5a9151398545e7532c30a76a710fdaf2e84df6b0f60f300f9755afe3951c160e9e94509be2cdc47711511f8c88bb8a96d3f397bd5265de4590153abbfae25e16a5ffbfcad6186388a137ca1223b1aa22e7203b489bdb1a808d26bc9952755c45ef5499744d67cf18bff2aa00ab7) (l 0x4e3542b170f1d8089141898fe31637544fe03d6323c689ec09921f5a29c2826f9832cdc4720e395fd1403a1d5fa1f01510c28260338c57507f358539d1fca131c2a2f3a9961853b53887ed797426fa277510ad61ec106e2af2eab5ff30938704bc9429ed52ae623371509fbc2a1e194019e0a2c153a14842d7feea8cef1cafe8 0x3436b9828b0552c06e8507a3b48a35e4643ab09ff8c5e414062b6813f8150270a7157ae3e2a891d0138e45411e343c3db819d09860802a218504c06718aea2d059dd22409c68b88a3dd51d4718a2c22d586551458707ab4538538ab5d2ad3e1e04d7450e70df9147f0140cafbcac8aaf3a99618586575e50c0962a055f3648f8 0xa55709a84d3043e303bf5eeeae9a1c1e0cd5c5a9e5eb07ae06a71113c0c77114f3772aa09a95c95f5d70b5c3967c59e97b25c4d7a55523c45d8a054d12b4429070701a610aaf1aa5b700a06c224a214429060d2dc328578e2abcab81a8eaef802618200a8c986a2bcc1df1400322d51c26e315d4078452631bf91426fda0b3ba 0x33964772db179a453397e9c5502ba06b43b4e92ed8b2982c011134e082040768684e4aeaa05802cc4d3f7c5d801ffa4aea2c0d4269821f077f9b4133c553be0bb1ae5eb09a8e1721feac3be7f1b6886fb8ae7005a02212ae237606b5d45cd2043cee539399519a9a723067738af2c9403a8976332a044eaa8a511d482ad62b8a 0x4eb07efc8a80882a7e8ac62a516ad524d23eb0e5c6166a51d556b7447dee5269c0969e5b129e9d5fed7d452cf135e9557adf05711d587db012bd5c28e1b04ab4aeb170c324114d8485c62f36a2858b8e9a03115010516aeaa810a184e70d00308a5c8977322a17c9284eaa05b621bc0599ab502bccb269fbe2fbb5d93aa5015 0xe122af326bf6d15582678aa72e37056388c2a1153b8c534b8616a65750387d3c23b5392b1caa3e9c455aa382c1d3feea2c6c4ff259e9e5ab940441e3f45a71694562d72e84df7b0c31c953cf6e33a2a3235964f3453e719c27583f701100cfd178c5a516ad568b24d3c8b8c30b5a814277891f817dc45e8d797528dfe562b661 0xe22bf430bce25d8147c54030e2adcc9d50dff08ea4154576456e045eae56ad416d886f92109ae5eb85a81592692c182bc62f20b53280c9150e274c0a7721c0655de5259a16a5c72abfef655093e454bb379500fe185aad6195e454f24bc5394f28474772e71121e147926e2a808bf45a1d7bd5265d83ccb01859e316ad545669 0x6d152f8a542a1a78c3f858655501b481061a21e70a838f22f6eae2a97eea80c3c2d68a5a21506f20ca360f135e95404eb8cf62aaf5be0a147d74b15233503145ab8ab020a304a1c5e26147159ec38deeaa50c273aa657f97be4e45d8e4a82cf0eaa2172432f5d0170e5c0d516383b406dc8eff369d254586e753cabe72baabb) (l 0xc77209b645ae330d9f22a498d93d204c0a6a2d312ee81ea960ae4abeb2e80ba80640ebe913b75540e2aa95ebb1dae48426b97ae16b1caa046c02876b04f1846cd0947198ee53ca09b6978661b3e45493d50144f49c35f02fe8b21116784df229652a185ddd29ae0a31650a90cafe6a4838281b08b2c2339a7292e4aa12be3054 0x16a280279a057c5945878dbf823c463baa41f86b5fe300b013cd02be2ca0a1125725516f91cfc39516d9e45b314dbf00c0ae9b8ab5f8c43b5d2a83bf6e112472b0fac72b0fad1020d11f9d90eaa3979572b5cbd45472e84df098e4484bfbd876bc608fae75266bb003f861482796c4a7a0ec15e9554af3b5523bb5724505038c 0xce9dd1cea5ad2c718a030a289070384d39c6f77558afc31d55171899f1c761c6e1e977c92185ae06bcda7957ce526bdc5514f54fd56320c89c8f1878858550b532d3abfdabdcbd42c671355eb7c1406680ad10fa5570dd76426b97abc8a99e301c84f340ae0a0db75d997af3a9e45c2d6f1502bbc8a8909a70511caa66073186 0xabe8bfc1000d536b488077a5169403caa844b3b055c55448393c8bec392c242e314339dd0e4704eb130ecc2e4542a528aae2fd54485c6284f7450a3206c0ebfc98eaa15245eefb0242ad5abd69d5c4d7a551c8613fdc376d10e1b4f6826dd2779d15863b2c9fed51c7e8b8e9ad0bd0c02114485145e645de44bd8ad175875545 0xda9ec224af8112348d0bcc02f2289065151083da0dea34d541a1798269a70c791782616a03a3490e571b5f56b31ec1453725444f7216ab5ff946c540b89787297ff896799f5548f508471659bd40f5d6545c500d3401d4f83e00ccc0994f5ea29b90a9903977b516d483442368140699cf21ca610841a211b40a034c09961191 0x8815f55b8d1da9ec2245114728908b977d5015ae5ace62238f49dae705c608fabcc23d7288cfd53fb504c60b1b37f5097de3e510e4309fe29b98ab914e32b392824afa28beaaaaa88abe5dcaaaa9da9181827f891f7b0c56b5fa2401d630a21ce2a08abe68163952284fb720a13bc48fc58bed28c81b0a90ce2eb382820a2ea9 0x1a038bb38251897be0e5f386861554061e24b48ad1ea41946c1b067b5a9974346bfdd8a0140b45f38bc92e10bb9a8c8815f559f1315ed00a9207ec3cea396d87280e8d2559ad54b8d288a014d38b977d5015a6d7d53fb504efea233b96b49d60b69847b4cea659ed4306868d7f0895d8a0140b96a59e7179258c809e10bb9d58 0xca1903612e4e9e914b38facf0a0c28caae3aa6935af40b9f55c2cbab4d1c558305c478bc123604be72acd9482bb361500fe6b5e7d570b2ea8047318133b220d6bf00158ac42a112a819f7d6855c595d05ed5782510b01d0f48d24606d183822dae66d689947b35c7967757e544371ee14537455c20ba8c8bb321718c2360c6a4) (l 0xfa30b77c1ccee1d44747a6df0583556bf7cdb2c72af509f608d34aea2c08648d0c4ce8dfc4a04f5f2c0675d8c30277891f6077112fcab8d28741918a06c02408e866399dc3ab01bef823a3d36f82c1aa2038d9b0a06e2157adff50c807e233905fd5e9d5587c8967b5809c41b51a16fa0d08914675e116731995d5515143921c 0xa8c6c35a08d34aea2c0864b0c0e904a1c5e1c567b038dcc91c7675147579c8397cc16c4351069a6611a695d45810c96181d0481da8055a784891863d864ba8a3aba885d8360c3fc297ae02ad3c212076a0e8891863d87514238b21cd6558c978ba8bf1a896e8c5cbb000288241d9623133c3e0628d80efbb5e302ca30f6caa12 0x53d14017b0c5412433e5c6943a0aa30c81b02e0023a3623231a689026bb9f537acc2b1b042a82bc5463e23de6f5985426ba3630c1c3e9e1086bc590148f760dc47d4c44f200cb33a589d71a578d12aa478e633d89d915470e2ca4867cb4ba8e5c67895592b9243dd45ee54831d5e0d53ce2362b00d7adff5031ab5f86440f035 0xea2c6c64ae569704e7a4c924ba8bcdaa8406572b1927215c78f13510c03f01d74aa31ea988ae72b14abfca00f7aa04fb67cbf2a8d804a32b23eabc51700ccc9029bd66156315f823fd96674b5d2c4ea36289548171d55c9073ca9473aa501591baee59232717e8103a8a0039c4772e6914cec975140011bb053a0838e1721ffd 0x6b13e26f5154a68397514444216b9a2601613618ecb27bcf23de2a7ee7fffd81cde10d090a7b58971ba890827ba37519047f8d8465eb057b75bcc03714dd551c7e119c482fcb6c4ccb44ad8ea02b449772d368a43509b6c1ec4adff8b49c5c5a8e9ad0bd0f7547e22296a4330349d2f14e53ca11d1dcb9c4a97a5cb985e81582 0xf8a6ec2c641e5088d6a90119db9d592546a5108132c394c9c01f58f804014dd6584838a011a5427f9123581c96e4c6fd996f75140757c2deaa393c8cdcafa890b9b551989a8e737a6bdcaba8b3e26b055297520c2a55e2cf6a8951cae8dd56971cde10d090a7b58971ba890827ba37519047f8d81d7c6c634a3d24666edd5c2f 0x202e59682391a0290890905e80a3ae573d2a4225b5d46237ae40aed607147520e620a3ad550d06295ca34341c467e88d5164e45c942abc24c5c9d42008caaa0ec140b9609b5f58a992cd53249fd851f5c537696521028846d5a4f4373901c01a68855164e400850727077172451a969a4e1f61bd4396c340120a3aa544da6a6c 0x7828ecd422e7204b44275b714b23a2e4aa8d2d02b81c10907590a942231498215608d1cc36db027cbbe39eb925dbd45377d6a212a828ec55836d292412011c9432116d15e350890255e0905e8e7adb9452d60285a835afc329f204fb45759b0bb0755480a57b3e2a96639cc29bbcb49031c42122828ec15736ca9040238ae44b) (l 0x3d7280012b6f2541df4e111059a52e5ca108c121e65473c5ad8a1fd0a04a70168ac006782339fdf73908bef90bf68d4d012851668d3ce9a5a3e7c58c562299e7d4dca5d6b5a9a574159d159cb2324553f5ea4616948f031c221914de25b4850a0a3b456cdbaa61108eab09d2572d5090f2aad69384e8ba15498a6f0ad870b4a4 0x1dc8bc16d5089606a6cf80a8287ba9557d5e3018012e20a3b55033b1ba8e77102eb9e42b6f29a7af5d593f9e0170852a3b28b404be51b3b0636eb26a9e3b0018c0f5da704cbb5f26a8d8c9bf86c9e758d8123415053b856af0d3650bd11af8faf91500f40a4d5d3151ad91ab8d57048b4d1d5e757f7f4b52c00152172b553953 0x1476eba4aa36f011f91af62bab27f3d1c7119daae42b1ca813d08dc0a79788a6f2ae05c5f0ad4785308507742950584af0ebd4d25a0a143d39146754a183a15e9547753fdf045ebd4d25a0a143d39146754a181cd502a1dd49178a577c514de45bc828ed9473b8817c896df538f60bab27f3c12e90a94b2141c8dac8d7a9eb0 0x82dea112c154d9f015214031756a09018011a9e9c26057622a8aaf05bd422582a9b3e02a321006993ab5c4de30480c00964a807d02f088a96becaf459c56a8bff08b6a4e744a8ac4578742bd0458ab5a3e52e6098f4ff52967ab570c6a5a88cff4c9ccac4491b9a4459d11f2ba853c1dcf5cb95c35a22f98a147afc97403be9c 0x789cd47a546f6fcc542377534ba2519b0fb61fc79500a1ab862826bb236394a0302a644b6d606010554a139d022c55ef9c0a5d98628a9f7c6a0b2a3422783b3154e3afbc6b240a3af149457955e853f859e9cb952e58b96ae64be82953b68bf1a580d7435bf1473f84ffdf16eb53ad663031756a0338a439ed7babd2b1154557 0x432f48a42abc6422bc641ab2649e854815a1d7e847f246fe125258a9c514d2c01caaaa565322e5ea3fac08a8035354551c02410c0b312b531d021ad16e95ad007a80dd355024b778a096d265455d2d8a0c000ee56c24c0ab050e8005e23903a86a3140cf1508f00c5381972f57ed6385a0541bea46fcae52b81c74a1192d6065 0x62a06a2c171e15ea8b0ae5be056ace42b146658ab5f1d4aa5c5854aea5950a640a75a6d14ca10ec52ac0c2914b2146b1b0a2525050a8dbf140b3194af427553e138a1009b53e04d2aec2654336be5e2e9709ec2514c6126bd6a924bc10915f88482d8423d44211ca0622355d4118bd4a916a7208a515044aa95910a350875dc8 0xdc59986dab2836967346ca8783616481aea0ea838a0da834a0ca830a6d60bac989757b2853699ea0aaeac05151c78cc511d196a8e2c652c983255594642d148c75fb0632eec31551c38c45ef861af2c30942818c15b31407512117eb9aa01540450c05e2a402ed50e45d2800bf9f8fa46b18b555a5168a8e0c59aef82c94fe1)))
open T8 in private def ad1 : T8 := (n
(n (l 0xe575a56fd48050fda0b0664d4b5ea91ca53d0574451d96ee50c198a9fab76528975025682675a864ac32239548cfd67246020250e870e8323936ec19d074094ead168a412750358a94156944b670ea50c547b50c149050bd75c5da542e525942d525d42c543142b571071a97a8e25be870a83e8e05cf94df552b3795421baa24 0x693ba8072055c0bea84c14d00090c4ae8a73e2d60a110235091753546d1780280e78f0bf57c199547458007be3393c366b16c1a898d63051dd46e380258d28e5c3a2d31358b60d44eaa83086d844d497f398962f50114d54ada8601628142f0130004f4a5004b70888312300d66c59b14355071c0364ea5f2072cdcb56a892d9 0xcb28ad600e934f8079227872cfcaa63f3f113c2f48bda4f8a3257492bab6467ab3f28a8281f9aad3fb43a345e0ba6aca7b0747a2979c170e5195c030e1568f7d94aa712df2a57cf5f59956ae5103a1ff7d3e8c561f04cd3e040025b3eaf4cb39289ad021a19807e0f76af5031cf250e5444fac5451685eba05c0c41ea3682550 0x813f352f3cb1ea94eb5f5b095239c148f730fa3719c3759f57a659c979623a31ac5754f0b022151b2355529172152f1aeab88b192978d919ea8a83717f35473e41bdc67f6024bc0013403c8493b0c54736359ed083590a9acd919eacfca2a0a07e6ab4fed0e8d1782e9ab29ec1d1e8a5e705c39465700c3857d9568f1b36140d 0xea06a6a25174820f8353c698eaf3ca4ca9a8bf0f46aca01c64ab57e42ae22ebabafa845db096c350d7a47b86ca1aaa3af09df26206105c7047561d01c6d1056428bc83b18247af523a70bc874bb8a56424101e701ff6343d98b2655097c48e804ef40a0586bf9aae881b47b1c150b0e32beca24772a557fc03d9f6527813048e 0xa5a680792c07e970ccb119a38477edcd1ddb0e507773ea908049cd9a208a450d16b26a6ad79831a1afecf27859e56c25fce8d4b0dcdca655e7954ff7cc086866b3f840d3d914f866a2cbd893e42000d156c4caa22ac687b39e5e4d23b7584c755a41ac35041806b5fe2c8c9425fe8d1e03d811a47669a94ce30885c311b1236e 0xf856795c0ef53c2cf2bd12c9ea88202be6e7c1dd948ac0a470247449422fcfcc48b60455cf2a3c703db3489a86b0d4464ab5fd8ebd18e9b57a80975554ac989dfc44786cc1a98e8c3964f5f88c0247022fa35c78ae71604f6a9a3a250794a2b872a2aa515f881a2ab5e342416a66bf80044df02ae87449ebf118048e045f7e97 0x8f4c0c7df2be2af8ea18acf6b3c2864a2bb4002aa8751ba54108c39856d60523cf658e950001d0e3a1d4631bd575b9a2624a71d1fc80e79ed43155554f0b3ca864b7c283fd1d5c53177fa04af29a990ada63a7d1c02354c3555c9033e40e97726a6a1ac35132a866a8009e427e2ab0880004691e5ba55a98e89f57d4c494093a) (l 0xd4fc5c00b02600008d03aac222410ddb0eabc9245505134fc1713f2ccaa25bfd5f456c168089cf2e34691350d67245c00500072aba65793593415d41103fe9f582aa182d5ca01ffc6f989bd8c951d723df14024b57a896d0dd435e81c08c539f57a6552bc43c914818e512a3db5f0a13ecfe40eed1eb8494997872ccab3c2f66 0xf44c1a4f0b3ca864b7ca8aed9f946cba4f50056013fa259e14fe42bb40e712dc495d0257926735074fa3801ab69ca727a802b023fd128345c00b0006600896b25700e93c28eaa8f8c8aa0a269f951ef951fe8daa9b3f94564f5959064a1f6c017867b3a9fa2515da7b7892a7853f9298103a7d60ba807e25b866a6615b5c926f 0xb69b6f8cc33500cf05bce88b5fd58f4aeda6dbc5c5bc991b4168fe552051f39644ad205977051581eeaea92b1bde075692d20d62d8c7555e1e4af0fc64a8eb8517357f3daa273e2cc5cfca11c8575d501d67d50d7b32a81aa010c83fd08fa650496725abd5720429a6afbac41604bd93d7a256610345c00b0004f6a18aaaa8de 0x85252d07321dd46895a4dbf97804b36bc021328a4b19aa66b0f4007b237fa4429d00a19a832a898440554416830a818d54bc4c8119051b1e0369d6c47a28ebe192830a0ba848a06cd73a2cd000a0828b2dad9952ce0bc9d7d4000e41090abac2becaab20791c004170e59f525896f4182f88530112dfcc497a2b02ba4f0a6bfb 0x5e99664ba1ace915cc7cbab941a23ef025d04a6d7ba4b323a4c3a9c0d2da09880944c3e4aa8fac89789fb3d7d06fc4c53a0563650d141a510ba0daa26113315059441e832b91358142c2928a01190b588c93a025f6f44987321dd46895a46bf853d8b9cb40b588c8f07b43c0db7853d1d5caf47aa875ff70f550a16591644753 0x67d5f50207862b815799e5fc5217bab1759f5548fd98120ce4e612eefac08e806dfd17c951700d3cc5ae9e52892acf515ba13aaaca6f55929c0029370f522d00b3e02445ce115300d00300f0744538b44854d09d556537a9f01222e708d64a7000a4dc3fe783522e24bd3a503d4c006e92301666ae5359d22c8551d77f0d8280 0x942a68c5b1c699e5fc125290b195c55548fc016fe5bc955e51c014515fa47f828aab2f2519dd1306811330011b40427546d23f7420f792813d30bfe1773cd149979fd403ae5453f397cb50b54576cd8be62845b8e95641e0e8802a8fcdfb2503f18509d4285f3542c515bb36a055e1d5ebf947558b46aa8b40659c680e7001 0xe169e9f0592a08ae9ea72a140d93cd50bd4586ad836bc9e5a6a299a3ba197af5f395e2cd40461675631da8eb70b5dbcb793223a55a3cf023fb478be628b8d980dec1223b57150a4ab00b4295fd900966d40cbca421d66009dbb18a6541100f792826ba0b827968a848725014ab5571d2c01d5c6d390ef1251680cb38d10afd9) (l 0xcbd250656d15bdd4b8008090f164d750afc50b5417fab61cc8b4008f61f101550aec30bba18aca4bf142d5ad99a299ff3114253d2cc439500d76950693f81c822743a507167c53f140e6f41515ce0aea132de8a01b35440fbd1426500cb48fc5d3d6f415142f5101ec959a8d216c235e2e0d664475dab745e2d3117086f58417 0xd4f42c0c903c6a0b81e87b8a32a38e5c25843b0c2e7860b302866415ac826da0ebf0eab4da952482a182db0021755528a481609762e0087b5d755527960aecea1537fe5f4d6895f59414db6e8727a8a1aa8b6d0296c314f7b72928a24b6da692875f81339525b0d294a2920385c7a6be92d10beaaa403054a8ffc0bdc2e26200 0xf50b765024a5ab2ae0561614a0329897e2e10bd1d76a0ca851f17804b7c147aaae8daf113c8e67cb40aaa761b4814b7916ba2cf6c0514dc670a1a1185ea8e5edd4276abee8108d6835ec5703129b61aff41d5e1b5698570950117dad6828b075475b82c52116e8d98fca6190066838a81339be5718c372a4b61a52945130e59e 0x1568afaca172871b7f0132ea2a07b9209209a62086aa45aca172920b575d614894ada4850ecb7528225a2beb2812d1055fc04cba8a81ef312d95b594dafb4f0a5d595585312fc519e61d8e00ff085065428f8bcf0dd49c5a62d76a50a1995fabe7f18acd14fa063cc4561576a71a7a1852884dbf170850657a3083eb4d4073ab 0x99427584c0970997d6522f6c23c101afe109b6b2c55a0de1ba83cb0405c6df8bf3a9deeb37c86a44a56d6dc864f5414dc87698765ad957194b48384500767908f0b952142e025bba94032cdd5a2a04b437510545bea4171301981c28b8bb835157f1312bb503ba0327a013287ea2e740f723376b285ea0ca83ca110d39cf5292 0x8b456d39a86b1a42d80dd45c6cecb992a0de9b0d4127d65641560a7949959aa0af163d560a02af4e940facfa05e6d59e27e93ad62512a4339e4385c01562576a6b16c65ca8ebf54a53802a41f206a56f974358906cb62bb55c00d012e8f536bc0ee87ea24b506f18166c0661ba98422654121ac56de0fcf942851dae40d42370 0x5c30e868b5c25594de88447027c7b4600122e3da53a624b506f01540c505d50aec30c9aeaa8c5cf481a87be19611072242f0348486917b617c285099427510542f404b877ddc142b692cbb4a81cc2948353523354efc5b4e382e45f54721133e578a42b3e0012e27104bb206a1d7f442e5484e1bc64d92ac4846bf140ee985c6 0x6584a7ab4824b7423586476da29f04db2baba93c0088453d818b61d02a0528f87554cff01550adb74612137a1eb5ef46c7800df6147210ae112ca06ebeb28b8d173a90ecab28cc0457ea7000a4dc39e8ad8c169561a282aa09afb48cd5647a360481a91ae701807b49bd744921b9219b601a82e0b5f9c060065f8a44968a3d1f) (l 0xa905ee57b35c0f36512da13f4139e2ac7b8a80025d76a582144aed86bed2336804225c9ba1c9569380a12d80c00291918401989405503150aec30119e2e76b7e2d6811941e51dc61dbe40d40cf0496e862f6291db68a7c64daf4f6904cc41080aa90fd40a814a3e1d5533fedb50f5af7a363fd851c847ba06ac208864bc2a90d 0xb0f4e0b3e446a29c166e5b8815afc0be02cdcadc152008249c415edaf34b3dabfbecba8b9d10c415835649576d40412ca1c288cb9e49d122382a50ad44550896d95bfd4495c0a44309df0c06699915e4dfca3b1c82a807ec6ed8cd836a147c00292c158be0645400178e018a748a94012dc03496084455d04ab42aaa7f62285e 0xae6a16300c23b2942be85fd57dc4059c966c501bb3f2ef4a1834665a0820cf944268e522990ff5a5c7778f6f2489ed241c2d5a357bb50bd6062f77405061a7632151dd6231022a0b2e00a0b2e00a462059299d8489e1dcecfd421d972e637f46be1a88cd599e012b4023c68fcd6a77afe9e8a9a62002656e02eb413059646244 0xc557a1311fc060a25a80ad00fe0359be2300c5308e985f056cd5b2940fd9edb145a15f4739f2abef8a284a32a4d815a306530cb094f4b193c78543c50a542be84be9b3e050f96b6170477f606c6831512d403f350efacc80a4e9f92661f2f3ca6430428da4ac4541c2846a12fb9c3c041a2f18a2e0cb1c02a544a6c1c7a25a88 0xdae05c1946220a8c2d3bdc22594f81522b90218288ea02b5d39f9403fdc8a2db2942be8e73e5103b66ab8cfbd2940b72acfc93a21cbbd3e0514a38a28378593577331158562abd0c5163860ca3b4d372719070b6fa827d4857528b8412dc1c22803b3c847db6a14a846b9ba097c561806423b4629b022082a2f6c9bffc0a30b6 0xbcd55cc5b0827ec58e0cb40f5c8d433ece4a8163c00f1816555c8c00d41a5043b80aca7d42347c2f5f917c4510cf6b45aee7820a2f27e221b8cf08a8460988aaad049eec683150f95e1558eb4006f5b0f2021df5de164d5c514291b0658e07e29a6e35b9548f703d453d8cca856023465d155e1558eb41b3ea0a5090083f1522 0xb4a14bc9e0e4d9d88b07514b41110548ac101bcee8090040bfb44bc4bd82bb10c9bd914e07a9c59659359de8e39b152319b9f9f94757249c334174fd95465c376bbeb26a81e3021d48be3bdeaac12500d4779b3552280f770151e9c125c0574a1e5fb4a1d283682c052b11e8cd5ecab36e32741bf1de622999a82c111c17e83f 0x3a5d1831531db00f48a0ba918b015cd144000ff5b0827ec58e6f6d844e4a17afc8a2377c454a904418e8300406f041e924e8173f285337c4a6e2d2aa090044d8a77afe9eaaadc0493e2c40e0b29a7982850bdd0e3f19443443c9add3c0565305d78b4b33405a30450ea51c6109e27e50a66f917c45f1940c7b6d41d2feca79af) (l 0x2e710d610b8c10f5097ea20d8b4dac66c1b9d5345d1a991b41f0544bcc3a50a17695d8d6e257b8b91e150e1a145cd5fad5f9fae7ca7bec028d7ddacf8b662886a0b2cf6ba428a0db394646926bc259c9573732a46f6d0aab2ba45295e40185371073da884a27f5e050dfa0aacf4b4cad9aa91ac1338ee7232b39ae02a0baa467 0x34566d08a4914ca9514fa070831400d1b2079da8143a5b397ea5f1967651b03aeda620911ca95e224af0f8a0a1c22e10a0b25662fbe02f00967829d5d096f30ad7665d057c559d5477b9155a9a47300ca02286eb392e3cb912df2bc9b2d7e75f117c65cb1732506541a5183a18acfca19ad44bf1acfc8f00b5e2ca28aeb1756a 0x4624da738bf19ad1ac72126db628d0db5975250c5b2bab85c3ceb03d2c83d195db47f7f86a0f2985572ddb40f24d001641e8cab03c351076e17167892d0c5a25bd44be52cf4a896102d4c48ee03173259e57245055b7fa87cbe52e70aa47ce60638c7d6e3d1b77a543c683ca63fd06a382b958eae1bada8a887f08a1ab4022a 0xa3a2c667a003d807e1aa86ca3a2806739c5f8212b843845c2155546592bbcd8370c5ba3aecc83059e94847b6849a04b76b2ea4a24b746520c355ae973a477d60040a192e70b5129a7d9fc8e746520c4251d367e903caba2bc934005ad6e126da9ea4a29a221247b0517357fe1acc2b8f28a2bac421ac414305a883a2e8eba329 0x4919dc1a08ca163866b4ba92932e99a896beba84aa05f7385a7d7c759d956b770a8cb25777a8b8848aaa053403f6c821bcc4250c176b5b597475d19524180324d1efbf0d48308c16597e2e430d23fa82512d657507956aff2967a50f9738514840ae1bceca29f1d403a81402f5256996881075128f3bf294e02c09e9452c1dde 0x156f30f56785ca1687580ff368afdaa0877ca5f314640d807d5c37121b6b28c7d72b077c2301169a87bdc794515d62ead3928435882ecc85c060a19284be3a2d46a70233a2049ab597525d1d746520c03588ec308ca4f14f4a11557603d2a11e3cae3a039d8c421a4cf10515545c4f87151a588ca19284be03cc3157ded65001 0x258aaa0508ddda40001c34330c0ba550a8469247829d80c5055b7fac00001298d3d045f5957f3375af144a405adfebcca94ea21f292c96af2694004008600ab4ba550aca64c38ef7051322a9245951f15d018a2e1cd47d9cd655fc11943e5cdd45f781e5af16a2921d73ab21b10d432563f62f2c57e257712fd1401784bedfaf 0xf7c261e287aa2aa814d5ebf15404515374528a2d00fc1951b19cae70a11de831699402520f040eff0e7ed92a2574506cbd9fcfa477db9a4533a49334ca002e08c314025bd88ba8f5e4b25abc00569940f58884012b46ba32986b57f94ad57f78c79411e85820ca2c34526d5ceb51a36fc160b8a14f40c7059e1e95034477e180) (l 0xdac83bd08caaf28b9cd2c1bd86bdb664a81d6649367cbc6ba05cb2ca8b8bbd49e58aa0521251c68857c795c95882b1895e41a291fe27ecf5ffa555047a3ba403b5d68a5a8956b704802b0104c6b0424096bf628cbd84e8cab1c044b535f72a2c45091173b1ea3241b95874a3b5c8ba846eb211af6c00900d524ba0e0a6d26b65 0x8ae7042570dd2a929c2e125185c2d0f77a8aabcf2121664051b4443a5115035b5e622f860ab1868d9e948f73c18f2a49f620b69868a2128851ac8f72f04426c8b1cf4b512844daf088310816d6544b12d68351c14375b51749536b63ab94601daea3bbc7b7861d57dcde690ae5777aae446155303841e3cb882b188345965422 0x823d0b13821e5068a67a8f031aabbc63ca062ce0a38053b19ea4da54bee755d08ba819f82077f873f0d95d14223c1c009403568d6a258605fb8aab6900a01ef6b286eb69af8aa022b23b4e7c29e83be0966d786420502d6ff5e650d3da8f8ab6b2c0611fce74b9c2870d0dd548f041320293bac47efe3ca2d699e20b3f214506 0x683512d67c59d9470508157ac476ec0011a7aa4af6aeb9d2a4ab271e9108def46c7c36a8c2ddeb3f23ca741412ba868b882cb2a26365a545d409764b80907001500d5c6712d4e15bd0223100015b4345ba97105131a25ac040054e1409088c47818d55de31e503167051c029d8cf526d5cea3ca0095a35a8d1b7f51fcfdab8f2 0xfb70f4968050916c37b5525d9ad7cb967e509148852bae7ca21fa4f554d9f96d4225496e881e875e21475704c535568190ed688534fcea32f68c75a9a824c4e83c1d2d2a14e60022883d7a12984ad07143a6d16a92cc66a03954e51902c0cab125eb1432162a351cfe13ff1e50946c415632c253d13c11943350c3a12faa4155 0x35512143a687aa12fd04a0ea8dcbf9289bdf497d450ebb9728a619f55f70c5b81a8f0b14ff29eb681038084a428017689cd30091005501d5c67b8545001ca032e06a090b035f41bffc541b5f42bd4bea504a8480550194506000398a297ee442eb94f481d5cfd525f8874218446467ca1c2fa4f554d9f3c9c7dd28c56ab548b5 0x60bba466c306e667972211b57efcbac3550dd44750d95330c94485009a3374085097c1fe83aac96f3d55eb2136607da2b7821f5685058a4ee65099417ee1ea01ed972f509d45061eb73280ca66a109a1a26b5c163389194984ca0bf653058851a152327f43c3d16fe5ea13ac8c140032884d03860d124c335ae796e421edcbac 0xf14d1f2c01774306fe4be8afa4bea2fd0a80a852f27872b6eb3780c3ba024fc14ea5a8d512f2a1522023545d4d492734ee2c6d788323105c058931c03284aa070c4534a0249ab44de61a2b3801d70041c0592328c509173c5347c3d5fc976d4450ea1bc323c0c7b4809eb3561712b5378093cb6a08018244046a8a4939ebb1e2) (l 0x29703a2956458ca77aa30236f4e5a389e08a61eb61a84ab461265a8e395a78113e815441462e2ce3a7aa33fe569e02ac7568c4a8cfa4c968f2a165b505fa273602040b87a8580a5623d19a99b706fe0e682a0b0447cc54055019407503146c38ce95a04935679e0022148c44850b87abdab2980eb0710a1b0b412d18a360245c 0x7cd5c0c265025702c2e504cf8dee805d478ba1c28480201f288854025f4b90a839fd5625002e7140ba8ee324d71b800853f1d4869de42a934c732a86c1812a8dbf24a224cf6d4af9d16bb1bdd43d5a7540e501d69b50917cb5c0f6e5048a2a19afe9231d06d5d41655711448a014ca9d7d05a6946a186468660bae180f169c5f 0x954e032bfd75233bdf8a3ebe4aa02a84aa512d997695003653001501031746e6e87a17cf2da8a936c5ebf4413e8aadea9450f04d40a05a818a2fa852a09a8d5d1a7a31ab57d651096a25f41703db977217a8ccd08b1e9466022da7d4ae5e35453988150d3920a5a0ca844a5127a03c6c51043298600040ccdd17e3e9d43f5a7d 0x778083b83312724150dbba84ab332b893d0198f9818e0e2944be207208ca60f1f6b4bd5299fe472ff5d757823374231a3bad2ea46771081ca553e0584ca2650081baa4770a920e0ef86404510bd16d038bca317b9aa4df1a436d4eb5bda92a83553ad6f0bd7a1c50e4711c9ce5bc2dfca472a9939208838a01fcc40a867a17ea 0xa95f1e614c00361189cdeb94465a997d45c0c416eaea2874791813aaafb4b33286434d916e129c05242124ef548380d704300e6fc836ad70a25d410c230dfb572faea02a8476650756664c10a661828920006493ac939c938c912876e4c05754314686dea0f34907010012386035d584c5fe8841d523b611966bc108ecca5006 0x3b04d96898549e60bcad7072d80fe10a886513b45ba8298475a2fbaa24a843d1957d85069432ac4bb14225f154a25a22886fd2ec0b61d66bee2842a3cacff221124f30dc3802221e4e07d77ae86538f7a5156ee182aa848097c6e0042850bd440eb98aa405472109485a12a91f782e52a14af858e6d801542a579626a079513b 0x22a56af45048152ce1745afb6a33acf812a875b71aae8ac41e092b353d9e2c60aa71a96ebcc292880e5fe8153c19a294042bce16a868a21b402c106e6b5419d43d538cf25304668ceb4a50917da51e5e0a9640be0ec3107b592886b860b0a12025f1b8190ad4325109ae62a90151c84252168aaa47de6b962fe42c549eedb0c7 0x62befae0738a9c73e2488674ff20a946ddbe0554dc2c6e10c38cde4e0a21741257412a4b9014fc227d40a6a2330494214700724a20497fa054f0e4e3447cfdf218887a37e13aef5e05a06335472d28a020706cdea2436015aa89d0504dca3c3461568f98554f1384c26518a804109523bb141dfde94706d5ab61a0586aa154c1) (l 0x21e7a07aa4ff262a05bbe75c2b35fc2a057cdcfd1ead211afdd5f816815add4024740883228caa037830d39d0443a540053a92e07710409ae005ad7f522b5c49f6add63a0cab342a45f895ce7a5ad1ec3388ad1a00b3806b782efcb772f04b57ac8647ec19f241d5e7077f625d81446e8e4d1c5a12f46d541bd535e2fcaa28ad 0xaa84238159002068a03ab1cdb0082de58dcaed6b75ae1453ebcc3d9ff3add4025f6a110645195406f39d57aa6d7b27b0a55ae144ba821801b08e035da54556c8647ec19fa914677ee54e3218c33fc2b47ac62a3735a423582abeeafc2b5bad1cad961fa830dfc802bc9af854d61a83cf68ebf3a98675c023280051177a9b4e07 0x8edf262a42782aa020a2690dba49da9769528b1683a0ce82b5bd54345de14215362247c1a335fc2b4829c77d2852a0e2cd8ba95f3da80419de7b5db144ae932e1d2905f3e095ce018ed211acabdfbabfd094410a051493482874b61808da97695288066134844da56d8b8baf3958e0f2362ab8a0345e90198e0d9595f6bf0ae9 0x81c9f2c0d500e60a55ae0f333b8896f51004a6900d3dd5f8542251caa9f934fa6aa91f89812a33432aa88229475780d79e568efca483ed2b6c584c2b54a0619d0c8b3e220f8546e385824c2d7c45140e10d4194430e3187a010bd53114496f3cb0f28a7ad2c5d01ea419ed4785521fce5085a06a8f3d0494a6144dd5408386e6 0x28e0124041288145fe8153c49a41404223eaf38845371892d298bb2c06a396900d3dd5f8542251ca6936bc4356a8430e35c01981c8980d019566641b77132db698a828f3dafbaa5a078552bd9e27e93aeb752e565ca6b16c23afa8a8caa941c437839d075a072c4c6651e7a44a8d0cb956c1ac2e80d01ce83ad04d6e955c032a 0x2c38db14566845d3077d28782c5c3067fdeab7da866a233434501d4797b785dd579c51a5a32ba50b056a512035429510ca25d40cf78a29846afb818a21b4c0501556e056a3cdcff2440922883c6e0240dda95a0aa60a96a4542a5f857b055daa23f1633ac335119a33a0e815afc2a3a1d482a95e31c2d4e956085eaf3ca0a284 0x7d54457102058d1070b170c211f5539d557d6f4125b16ba2669a215daa23e1136c5159b322aa1e057d54403839af54864c8aa87815f55115c408163441c2251ca69a215daa23f0e36c508cc8aa8afaa88930c2370b2f311df0aae6c859308dc039d5a3c01da6b5c864c8aa87815f55115c408163441c2251ca69a215daa23fc3 0x84620b437d9a0fdead80a2aad6abf1ae066cf888a32345ee83adee1479d89f700fc5fe86523f4ab2453d8a808038d702e57eb3a28bcded56694a5a3a5284435c3548acde0205cde5eb48d8f04541051e9a91c2d4ea004e952f94bd5049cf2824a673ca1968920e24b6035e5d42207072780b2611b8073ab47801dfaf54861e05))
(n (l 0xc3cbccc508420dd6a4215870a0c2f60867f98e6d808bb4a222378016370f2f32237695ae01c0401c2830a1baef8bbcaf5ea716082893d4a2ed4545248424a26003e06fea65487cc576908e1c2830a03dc337c1138965da56b9b32ec8a06ae20ab1e8b41be7553e9087d46de714310bd7b25ed14a2416add42150d5308653000d 0xa25b768574e264d1891d44037012095ded15cd4692fa4370f270b86eb8a3515e9d281e947c151d7d27311d6827da51b10ce44ec4d4f3000daf4a2af486238e083b05ef57b853eb0ab606fc799bb159c2b863a341d6bb4bad2363ec051cda8478078e5ec5220ec170f511d6264370e30f7a09048612808ebd4820c2edcbb6a8d 0xcebaca97ee137821b0d1c71e8e2d2454585a955cac466ee0ae9f048d21d6baf4949c192e0ca1d2e18289bf2f08be128a2d3010105e067d06941603cde1d402628a948c9ba864b832e180eb488a9383ebc22ef6b8982ce0c284ad00838f88a894bc82823e218081e3a24f6a3508543e508d5b22bad48a091a945bec0483811284 0xa6a03e2145bd8d9ee0a0abe0c94335c1146e285e6064b622ef5ac80687b3e00e1d6cac830f14435da575c5d6d6c5512dbc32d7c60890220c6c6d0bad2d88a3aae18d6d599420a866b4dad32b83afd6a222580182bccdebe156975b2b20c415d9d7595b0d4bf706d4175289adab328415a6d69950817eb525152ea14dd65620ae 0xafad90bd923b16749b7f1003cfcb222c62ea1fadc4a7161ca876b502940aa15c317f052ffc50510c2372b137a0c2cfaa099ab1756aa50817815ea146f68cae0cae2cb4fae001b8b1799632ef5ac85cd95cc41001cc5955c4780757c194355fa143750abe46b23b611b55fbba87ca2835e5b1d41759f144f510ec6534fdcbf4af 0xe4adc784ff123e71a2ce0daac81054945722ec6b500a2042826d9c6137d00869ec664305e6d5ebfa2fe2a49aa7d45e5aad529d80e3cc1dd25371f3b0dd46e2e5e624c04163a9c47a182ab9299b0755c5f925999126a9228743754a5e1e569f106eaafa3e36016e6439c4992d1e2d6f316008887570d543857055544a560fd403 0xb2fa2bc429876252fdc615ab946aef8aa0cadc6a430100c9d1e1444508da1e2dc6bd920292c8b956b0553107ca1da83b3154e112884a2eac20f899d135ba8a804861c7faa84adf2958e0c8ea976683f568b0e5b8730e5a801ea874bcaac30717b1a882ab13a65872876b712f6480a4b22e4570bc4250e5ac730e50e96a155317 0x4afeabfba8e4215095410d868e3b743a68f2ba3283ca4a20852c83b171ca22289cd6390d01e8e2881d064295f73a9f4af9880a152e22a3b74795a8d6b251a542aefeabfba90793509bf1c514da4915544385177a574f73513da837823e312cd58a0f4129451c7abd4c331735798a323aa494fdd9a0794415c399fad40a012c7f) (l 0xfb506f0c8aaa2180894d2223b4423cae8ca4a23b16749b7f1003cfcb222c07ca7d2e38b88a892b1ede1d63c2ca12a2bf52ad4cb0720a972a5fd57f75a9540e0f4f05370eeacd52fdc5557a157c08908691365c445d99445e94409bc620eaac8ec9088bb32a98b0c1c63d2cc72d8946871ea483dcea1f2880a1ead46b592e22a3 0x5d01477517811282563099bfba88abc4afa4a39085483095483b8aec6b66a909b303c232fde33218212e22b5004050f547a598e5b12b4cfd32b9d5167ea9040a4d283ca4134245800c7225bc68081b0eea24b8f47074b9d6a004db09be804502d4d4695099bfaafeea3603609bd529efe5e3d6ff51ada483ee6a27b430d81de3 0x2a39085425504361a3e22a3b743a680cf8e2e3aa2e3482682041bc40515544a4b1e22bfba9a40ac673539cbd2579d4d23639b52fddc31eba01b9f4bbd5b9144a6a64230104907579b5ef14757efd6f450697c6508fa32b46aeaa2b902aa0a082cd50481c08906b5faa643110f115789510fa4b5f11df179711883ab500735b53 0x91365f945df5444414fc227874b65ad92bbd7f92d42a25a8a8bb1a98695e5b2b4817eea3b76e3ec141d791a728f5ea3cf46251f9475772b18b141c3c51b8e179893010598a3d0c155d862ae2e7cec3a514a547622bcba9f4a12a804445e194565ef14e2c1d5141b8e2d40d014f2950c6d7de584aa102842a2f1f3089403a328f 0x3703c51e6e7f92204912240cf912ffe9173c58c714545218719c6cac02cfa51114cf5a0942ed91bd2ffcce560961a159c4b099ab14cf3e0eb2287451680fb36fc416b8282af83a50ed6d35c7a9f4b8003609bd195c27511146c6c8b66aa54f7eea02024254b03af234e033c3cf431d964e3f29a3e28ab29b27dc3229b4255af8 0xd08d224288ea2a2dc49954072f3155cf475728a0856b0751ed42c68bc05bffd401af944b5f7146268cabfe282615512956358ad50bab2ffabfdaff4a01388a2bcda9bc8990dc4400912a987a9912f423c446a21e67a99ca456cc0f848a628b4f3f05479d89f7f1946568ccd1aba95a0aa6a8943b5fc97b05662ac43fe897d048 0xc82adca4252c1a8914342b1e92ad9b9ffed51afb4be6118ac60a6ab890bb12f4e940fd656185c21483f0efc5b90072e22d7ff1aeb4a0034636a38f56292625b7095117bffa9d4ff57db5177659b8fea31752ab849559106a2450f5736be880acd8453218f55a86dd611a4378511d6b6542b14da09dd0ba8533047e6ad0ab7d28 0xbc002c32513d43450e5429eee62df7e05191a34a800d719cea5845071088fdc2d41868c7dff97ff5003a00b452690954957c06fdb7a877d0ffbd028cc7121d3291aea2ba807f9328f3d1f1b8128d0a34a86fd1e1ffa892a2874366ebabe0ab9484a58351228685440092134863ff6a29b632c63dd6eb0e2e8eaa328f5b039f41) (l 0xb204a542b04ee3a9040a1a5655046ae7de6b7f2a00af98b4a2ca8b0a2da8d4b93a8f3d115bcca8aeb81a825eaa28851ebe09544c5d2546857f2a27a840720a942451e36f4155cf1e19da1b7db219dc143a6902a3d28f8a958d7da6c86bf040b9432a9137f2a00bb828b0a2da8d4a32772751e7b898bc05bec25019c02056bfd4 0x20035c671b7a95fc2a344c59fd05675c84e8d1b26aaf5ed54d1f16152bd99c74aee8afd0054ae6243acbb8d4a252ef6a1bf4e2cec0a012b14ba0908902a3df42e55ea9d2d64223cc7ac0095bd34a3a5572a88006da3358c94cff59095ac419d892b380e55caf207ceed2a84780412976a55eb1b1572a20d20036dbda8873572a 0xc546898b3fa0aceb909d1a314009088b1d2055c31efb93ada7e350d10b1d1294516f42bada8b6b782c23234e0d920d105c7df2150e7e2adf4bdaa89bd347e885ced6e0a40a874d00a058f01ebe09544c5d256ad5b0c5c588f552bc684190ad2f0167ae18f7dc9d459eaf0e856f00b6a3efdf4bf028c8d1a54345347c3250e56c 0x6c95fdd4575121422fc75097b5c2944a3d3483570c75721d472500fc7d593545fe825e39a920aafb8e2a0104e90088b1dded7b142d7481570c7bed5ca8828c69030d6f6bd8ae856694961c48755af3a52583017e1b4ca9abb9424584a5ad65169459516145751294516f84a81601fe4eb61c0d41208dd1a94386b0804bcd553c 0xa7f76a22f8f271b010578452180fadd4e594026a4bd8610a40a896a7164c24b261e94b247a0d8300d90963c3728d8a36af28a3fad12a147b2bbae97b4528c78b8435d491faa73cb2804d497b0c2146c5205428f12947b1865da73b5149548fc56292a147a58b1b2acb50e14c6f8cd708bdba8a0a1d2b8ce2c2995b27dc695b21 0x50e17bb51e9ae33adc0293520d9a74aca02cad47235060c12180f1ca98a5d3614d4524148f7ceb19d17681e5c4d74c50036288969c348d123265c8d724516d48625a33c80404228d2a1c2d12b77aa59f65016d4595a8e46a010160c61c28a8d19dd08f2cb4054d653ccd5535d454e902a2c2a59b60aa3d4c897a59713ee23aca 0xc1a79424110b2684b8e2a92a5c3804bc1c217845edd43350e96cb51c94385c1955a38ce34ad90b64ac07fbaa45890bd12d64b5c2ce63ab83aa6c2e7583caa9e98a80a9c6432ea144e3541f46da944151a3b34905033f22823f7580cde0d2a016b1294744af2aad7ada8def8ac0a3c485f8f0e56e8067dd4bfbaa5ab20835d400 0x9e089c22964d0971c55254b87e0cdca7a0d8174af441138c55d155e983448215d7141d5758a112f468e31a5117c7851854745fd577805843d120ae13d2aa31e10a130375017b68aff4b6328aea12f422f06556944af68a0fad7f01dfae94b2ca302544a51ec6c7d72151700f7c30a8eaba82c70e757425095c4a50a4e0a46117) (l 0x4a0afa52242140ae84efd12adc1c94aef197b1208e5cfae4aa4aa409653d317a25288ad3d4550c81eaa5e34aac4b44a9aea2a37d2008f1d4385eed4d1f23964aba62a5b319ff29f8ea13b79f5e8947d682647b800a896824482c11e0777f75010820dc50e17bb5241cd82e44b5e171a129747691b0688c32c854785185425f06 0x20b047890a26ed377fdd40420837146f6870bdda920f1208b6c261db47c68fed3b00812dd86451d97425ca05934255255a0f09883a817d1c1a1608f42728ecaf52dd90f4e79615f40b6a5b755e8ec2a88b1f1040357c161554a4ab61ed9a30b68aa25fa12f1086456a9dd110f6d83a2e4cd653cfbb50dd44b5db540ae9d8041c 0x906a44a8f000ff7451cd7e35197a2af43552e7c3c5719c6d5ca947b6872a492abee08b70651b1446e825f5d2e1aa00b401e8247451d5422fd729e7cb7b1a811894a5107c33043b5ca802d008e8a0913178f5289ea28d2ab12a02b44a9aaa6bab26a4828484b86241621f80ffa5fdd6b2541068f902ac712df94950afea25a091 0xa672058012ed5ecbe335d50994556b86e7637f5dd140268cbd40d4b2ca31cd4b9fa2d424f8545d8543b50e1a10ecc6f17107aa19e9145c41ea8f6708a7114135452e8a0b9fa83682c052b11e8cd405f59b720fae17d60a0b1cc07aa1b2aee8b87031a1ea8f67098d2814bc05f421f1e0147894fe01eadf6ae8516d58a296aa77 0x8cbd1b1455e908a32b77450f1a39aad7e46352e380be8e888f5d2285816947859a94be8376d40966f3a50eeb0d5b1414ec08002fa3a2e915e45ecb7c035ea96a01ff3030c555bd8a5aad5e462009a84789aa29b42fee7ea1da8cdd0876637ca617f5a87803d11d885b520d403f0585da00decbe30755f2288e31e88ec42da906 0x29b3f68a9402985e2e22bfd29d0bca53e89905750e9422210485ea1923f94965197c0e4b920bd6e0a00b6b0509d432091d3a11fe14122e6c91e804f4476216d4835cf8f22f65be01af54b559dc4f5c80972c360d7630e5ff02e340268faf901a8698a16a850a15b433ff02e34026875e7637e500b0f143d5ced387e2e21e1f1a 0x93c517105c4d52ebabf55683ca85e83e54ba6027fe34d5f851e22f4d2758bd7a1396e85c2500c10da2b2b1c735140c305115a14cc517fd5dc9432e3acc45c570dc569bde51cd425f906f4b9e553fe851f148af0c5fe14c6f3f949a5345c05eaa5e1ea8b4a2228e453c11bd45d517d5b3d1d433e916b04387562f12bffabc2a4c 0xb57fb50ad447ea5ef1b7e3075da5f05490514da2154ffac5139441ee1282221b70c3103d152f589070e5493afd7af584a1166009c3fe888d08ae4b42d5cf0cd4324072e6160225e72a6a20787fd10da01b406100ab450ad442a9f81ed12152f18fa1aa8884977d5a2aa7ed1aceb1657b3dc9432a478c5b4bb602d072b992c494) (l 0xa82733502ba2128faa44a81eb57ea97dc1edd902cd0844681ff120b1a7141f946950b1bc123dd1892bd0ee54077841b8765225403f71d7105c98787858bcb2848bdcaa5f306ea1d28c2a442be63eb400ec0632ed40ffd9442c657207bc5aec81d9489551d712533dd5a2b9f99a80ed1cd453f0143e5717c28fd554625eb8c8d0 0x3beb887c6aa6a4d2819f4d648a9f4c81628b882e26a1f28edd115c907f796032695c470390faa192b494335e6160210ca1ff443680c0b18928d8aad2f31e5733518851e007480403b6b4580cdac9a514f60914c73594b26961ff711c78f8885e61480439a90cacfa934aaa7886d008033640eca44aa8eb892da4a00755a40639 0x883d111a3535c953f949a5345c5ae8159f40db64978c8d2695657139a4cb81fd0f947450a3c7c6d82b7807d57a0a33055f45441e886deb15c388cdc494a2b2886d519972a60d091ea01f825e5ca322f58a97ec20f50953e8c4099720da5115a2878234850a975a512542a698b1c082c6b5c9157340d7335d500f370acd30dfaa 0xd70bb3280ad01ba990c0026787886d33538623748b55d0a9a819ffd2824dc514789a324bc88b5ba200909d043a23aa60325ff608d6974c50bfaa12e66a01a6b03bf5a5d3142fea84b99a8f2b105241d00526954afc9140f6ae681ae66baa01e6e159a61bf54773eb54d49a5033c0b5882916a48a807e43a9e41ed49a5709c3fe 0x981e045a17943440376326e88605009168fe52694d17125bfea8263534446924e0fec3c6e08da5573015b5c2a00a4d2924e098b8b2ea523d4af2695c274c0e12540b47ca3c820f43ae8faa752d25e355ef52694cf7c9868208b6aab0e864e3c60512574751157f85b09783c1d6f0030f0faaaf38984f043f493045c52086a2e2 0x82d3bb68f28981156bc463fd84b672f0611ac21b4575cc9468584aee8a21b73251596e24caa0397b6aae7a3ab94056b16500ff075bc00c3c3efd863ea9f5b25ba1738f9d24f66501baaf3ddca34b7eb51a7a4d2a8ee2904351716b85015a1628e8a787f58a8fa926313e48a802934a47f9800b1492752bc6ce8542014ff5e313 0xb821f19aee217895e2d6e551d5a2b7474e8a4e221188aca6b02b5a524095751a800c56a4bae24b7228e9d1ede1ed67a3c522134a613785f44b306eaa43ad6abd1a8e233f4c1d4420930a60f2d09305ba250c97845088eca015b94034a280705538d4665cb943650b1a033ac50f1a1ff441eed2a9911f5eb143fe883d249a8fa8 0x572d528d5c37e4b51ff02ec05c694365008addb39474686aa1a286623b5c3ced43251916ba5ded48a522d4f3f1d5a313c8845743aa40d48b6f8ea298c77aa181457506ab42ae158b14cff9f52063eb84fb8b1530bab2660c494d7f40d7300aeb8a34a86318142c58b1778116d50b21b63776e25b814d245bb3cef557c538c40) (l 0x3dcc1920f146352898fa92ab192ec89605678986c5ca1ee618d41e796051ebc26757dc90760978f5f2d60afa55de049a882b75a893d12fa37ec74f027a033e75201582a1c2f00bbfaf06aa47810dd894121d28d5d24a6499744850e35b492750984b2912217a410eea5025a33aefab5ead76a391d56cc5cb96c3103a3434785b 0x621f5af06a47ec19f13fa49523c04ee42bb980ad153a510324372880a31a9288e3e9d4f6d8f571ebffd06a38865a2a31aba0b8d448f90c54801ad7fcba9ce86354c3e2fbc7a79ae2c6843bad409ea3afe6a910ad1243d4a7554ffa55197e4012ab8faf5aa483926a4e288dd127a010061d0ac55b0d5075f6946958c944051436 0xfcb5249449eff6a83a80c380780e841836c55f694695a80988dbe2da4405298452b42bb60d846621a90c083702a4154a75345c63525ba24f7fd51296f8b49b4ab892fbea43103529d4d17c59722a1da802bed2a8c018433489ec06252ff5693df171358c940fb91670ab606fc3b50057da551803088e8e4d13bb018cee097944 0xbaba8d42d7e47af56b5fae670f5579c621ca82ce19825e3dbc35ade5a876a34750572597625b4d6eb5167a1d28d5df4c7b59e8f1dbb8ca8f0d02571d5c8148554cc84520d486526149a526d49e54494403f265c92787da2aa939859b1221fc6a8b3ff05e9d440518d4325cc2aa4b455e84e8208504dfd3a8c6bf72bd0b8b5475 0x93d70f4050dd77ac1299347ca25eb8d2b62af06b816a1e9589aa2a6ed35243e080edd611db2c05f932c6e52555319b6443d7a62f33c4ebc61481fdf577c58c970f5af56c15059cd41060afa5580049ab06a53aad5e43f5f30e55a25b20885ead7cd54c56163efe89560f8cdc7f3085a19fa2a41ade4c4e208baa6b02b5a524a3 0x24360334fa264b4104cacde04374050486eb25634aefeb61ad82a476c095c81442f5a94ea991c5c1e643e2dc7363cb510e32a46289aa2a6ed35189c22190b18fad8aa990ca47c64a13ec2c05410846831a1a12fe1cbbdaa63f786bd1260978e5e3d531db7d50ed4695d2b135454dda6b75a8f0dc3d459eb86e98dcc6f872a198 0x32b9687019b87ada6b7f052994c69647a8443213ed9e61cb7f37b58c942c0544c84aec12f1ebc72859bf11532b578b3dbad71f5025409eab4b05454e874a1ca86624f5c328aa2fcb2f00bbfaa25828bdd0e3b455aad52730a01b3d5b8208a53a9a2ead31f522d6aa50b09919dec55b0d4695521d32789d690bb738166ce2ea95 0x5b2214c9f5b285ad11c886e34a88573608a572215cd6219179a11179a0913ba01127a322a8cc8062a4cb6c2977d5551cb2aeca53a819e1da8d2b762325b157725dcd723502fa06740d68cfdcc547c50a81ca820d0cf28076a2334486883d8ab41bed155487b2f30adc00362ad86a34af06a703835ee853aa21ead004ee42ae71) (l 0xea7127d5fa1de89854cce205d331951f6d7c6d687bbbcc79dc38a4c2b85b71e8e3a261a347d521fba4a84bbbd158b5d891a814ad7ef4a47d179fcc2a65f0187372e0cadf820b437ae80a069dd9e50a47ad96b6caed0a0a2e46a06f40e681edc994525fff3ea3936bde6448a854e0fcc5478092f2eb9ea8275633a5211aa920a8 0x72c521d14552f912910eb0e5ca94fbdea4bcca8bea99cc7dee9c4d6f8d73371fcc2814d6c3c14ee60a0c342a0c6d78823f49da60e6c5b68dbd211a09822ab1148c5d3cc22615ae5f088127d48e52317285ecc6f5d117cab1d497526179847927d48e523548c5ca17b31bd7445f289754cde27d46f57e8d2a4cd634b2eb679bd8 0x1eeeccd46bb9b7f079a3ba9a9b32d389adf055a9a0c5e3856d0f3ba6a843dda545453583529ac0ad6031e524aea24149352ad72c5cb142557e54500fdb44cb2b4f812e798c2d3c996a839d20b04db7cb9592f9308e6120bf5b1540940299fc99ecb6294ffb9f2ea8ebe64a150646ae40490ebceab05e30107eee0d33b8c7f051 0x7945a0f84c0632716c958ba72e5ab9ca9b8840528d17000da354ca340c77395d394ac537174ca1121ba6e2e9ca522ad0836ef4aa2abc49a922a562e5ea6100fcb81b3ea9291493524542a0aaa6e282dd0dbb31e5ea416b5c825cb5569725d78305d72e588925a2c134bf0a5a2e58a9901851516f85071a1c7461eca48713b745 0xc14fa126cf229cb3a4dbf8c8ae0212975c916f1000b2da6a45afa43ca6971489b802609077a59475c37680932693268f2dea4b7f38a1cb53458c170e7bf18aaa2b284bb06179d514e86a09d586abe9d4874252eb923ae023cd679de812370ee84baa6871e8f89ae5ea04351e0a0d0882ca4528e0de814b247f946ac941bda209 0xd7245bc005059596dcf488c53c86fb341c1de944b28eb94ea0988413742e71439eae58aaa2b2b858a7a0523141397a8c2d06159251097db450dda1cb456514a69f047a0500830b97a945928efe60b018b8a9a6c9cfb82e483e4829165ebb5629b4926846a71f74e0ee0502bad5682af50bd3aaa421d370008f774f287bd8cc4b 0x253ed5c83f54f32184b877a5d6a9f6ae25c0bc4a33045a95100e30eaacbef394cc228da9938a7dce50f7f0aca3aaef08bcfda965447dab8845a01c6b8148952294496e501cba1500b408fe9ea51a065b9d289fe852f070682af50bd3a90e87bda5443bec3aacf281fee728cc4bc28da9938a7d18973555390543c808fb8084a5 0x3412f9489c67268fba65209b8d7aa56a9190da508b662ab498e804d33141d443c8d4845d294f20544cd0e52e150852e1499f6a8792e25fc14d1f122e4d463c9dc3a6486bd4a910ae933fc033da5c56a00e13626a012fdcad734553cc3aff5549d4f246423944374b851d72b550212ff94a6ca8263329308a3d28d4066d6a8532) (l 0xf618512962aa022d2778351514dbd5a803df395735ecd04e30e6b5031550116805720856b75f064934c2b5ff76a3b2a52a010f1bf9280dff82e4aa11ead66a5ea96be003d5111cebb3427a8e6a136ea050096bf701008a4cb7c45367d0a750873d935392c0a6d01842b5baf83249a0190a24c22839b6a19157a05749b547829 0x3f299550d9fc942ba6abc49f708de6454ecd911d7490ce503edeae13e5006ad140854005780560b661cf572047f304cc44ea224a25caee7d948930e5f2924be52cc1a88234a288e6535b48c2d208c6d24ea6c12493ea48b57217b9273e520e7ca390a3a311f1a2905da2105da1905fa1105fa091c7a0114d095193e348158c0 0x4d5e3210f0f36460e843f5447975cbca966f14843b31fd35580a5597c5af8eafd41483e7252d5f8f0727402562d7140052bc5ad7ec9682847a3ae6928c0a56e5ee2014b3146bc12fc15662d6798ebc1fa55df5aff0f59ca39e351b633ab1104560276008590a3c0357a2c22237fac2406018a05a02d4120dbd7ca25fa52812a2 0x22397962bd92d0508f42807a9aae1a2d8d05ad7b4fa474718fab958b05c38c806e347748012b29faba890d6d33031de91168d452a2f48e6eb23891b2917446f099e51efe409e4bae822e9938c1df39296affe44052acdfe90fdc4edfa546f6ca6b36d2ae142807a8e9e415c9f680a534bca340529a9e01f5aad3a20a453c891b 0x64839f445b9f00c7f74c8c7d608fea34746aeb84127b4b78a3ae6afd18d2150c74d6e9cb70ff83441e76a568954a89a39316e7ca45e4822ed0ad49482756cc6f5351239d444914c8d6da30712a96d2fad54986ad357db2b904e123ebbc51d700be0fd2aefb8428f72d33caf99fd27402562d728967f4159c9d005edbca052cc6 0x53658b554884403f191a23fc082acde9b1c9b0ccb7954ac1708d6d6677ecadf2b618afc7c18175661d3c44421b8b3f78871d2084428f508d8d40be46868d4d2cd1cb4991e28ec02091482535f816514981e010485c03961211203a110480419df26023038a7525d414bb6a64d25181adbfba856375a8b153492287ad8a254d76 0xf0ce25188641221461dca455ac449148807c79b7f1f1604d569f1f0e00972b492c5d66030a863b75800aad7ba4c29b3c1ff99ea0328e8e597cc2552442b846a68dad1bda7180940d009461739546219148a0ea10b1154b092451229cb4751a65b88b1dc880ff3930dd9adbc4ce52884403c823496b21bbbff28f8302eaa9accd 0x99ebaba0655c5f2cd255a778cd2a6a432b4e9409aa07f50204d566fcd574d52dd4b952ad5ca448a88a201f1e6dfc7c581355a7c7c3a9258bb75800aad7c40215204c234b4cf584aa4b236b5e2b1e094a06804a30b9caa31148647d71b5b0954d0d2d09168805ba847b006200d2d848dad58865b2fda5cb8faeb96813b95c57))
(n (l 0x604f751941f505d73205284bf33a2d55322ff772027bc622373496eb3880a51cdc744792654d352c1536b9e29b4ccbbe981b9a33f562711480ea973e892d5780485bbc6223734f29e21288012496dddc5f19da716042acdeb9348a62e7208ded70f02037824e196e3f02192b9ca238b4647b02027b447c98b4598824235bf3a1 0x29e08a1e5f16a31b44a6b56a0fa84be392e3edd4356cb0500bc59bd854e81047f55507d4fdfd4d68c0c1d51141f5b884eef954c1555a9c71eba78b4124c012cdab301c5317e8c4248a1143cbe2d4636894d6ad41f5097d0210dc643865b305a5c391cd8cbf0c730754cef308e45259461c123108b8beb96582ac48f401ab36e1 0xa840238341239b40201b452010f1a012654744a180a8ca0fa82eb990295d233b48f401a89fe716042acde5828f932e532f1087edc8f2e69888dcd1c3bc98e88f24ca9a6b394dbe4f01565eb4f25467d26591cc941b309a032a71e0b2ad1e37340dddd8aff5c8c57fc0241bfc05888cfdfc0e19ca6db7c0a5cf962a0b6c2499d 0xcea108255d7e412e5864231639a402ce79c461e93fd288e6e010f7cc4734841188e4d00854f1008281a3059048050cf2150e2d6fd7c2aeb9a464f8c07d56af092e14812aa10fe00123914c1d548abee2118944021924855b16462112e1cd2d944804d950 0 0 0 0) z z z z z z z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 64 (BR.at allData 6 777) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 128 (BR.at allData 7 894) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 192 (BR.at allData 8 800) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 256 (BR.at allData 9 770) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 320 (BR.at allData 10 740) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 384 (BR.at allData 11 744) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 64 448 (BR.at allData 12 919) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 64 512 (BR.at allData 13 907) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 64 576 (BR.at allData 14 869) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 54 640 (BR.at allData 15 839) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 19 694 (BR.at allData 37 506) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 29 713 (BR.at allData 65 254) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 38 742 (BR.at allData 92 846) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 42 780 (BR.at allData 123 700) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 36 822 (BR.at allData 152 783) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 27 858 (BR.at allData 178 825) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 21 885 (BR.at allData 199 567) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 7 906 (BR.at allData 223 837) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 24 913 (BR.at allData 253 865) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 26 937 (BR.at allData 277 527) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 20 963 (BR.at allData 304 760) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 26 983 (BR.at allData 335 766) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 40 1009 (BR.at allData 366 36) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 10 1049 (BR.at allData 393 27) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 27 1059 (BR.at allData 410 1005) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 36 1086 (BR.at allData 441 924) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 43 1122 (BR.at allData 472 607) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 64 1165 (BR.at allData 503 514) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 64 1229 (BR.at allData 511 14) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 32 1293 (BR.at allData 514 31) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 35 1325 (BR.at allData 545 450) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 30 1360 (BR.at allData 575 702) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 64 1390 (BR.at allData 606 189) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 36 1454 (BR.at allData 633 971) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 6 777 h c1_ok
  have h := step 64 128 7 894 h c2_ok
  have h := step 64 192 8 800 h c3_ok
  have h := step 64 256 9 770 h c4_ok
  have h := step 64 320 10 740 h c5_ok
  have h := step 64 384 11 744 h c6_ok
  have h := step 64 448 12 919 h c7_ok
  have h := step 64 512 13 907 h c8_ok
  have h := step 64 576 14 869 h c9_ok
  have h := step 54 640 15 839 h c10_ok
  have h := step 19 694 37 506 h c11_ok
  have h := step 29 713 65 254 h c12_ok
  have h := step 38 742 92 846 h c13_ok
  have h := step 42 780 123 700 h c14_ok
  have h := step 36 822 152 783 h c15_ok
  have h := step 27 858 178 825 h c16_ok
  have h := step 21 885 199 567 h c17_ok
  have h := step 7 906 223 837 h c18_ok
  have h := step 24 913 253 865 h c19_ok
  have h := step 26 937 277 527 h c20_ok
  have h := step 20 963 304 760 h c21_ok
  have h := step 26 983 335 766 h c22_ok
  have h := step 40 1009 366 36 h c23_ok
  have h := step 10 1049 393 27 h c24_ok
  have h := step 27 1059 410 1005 h c25_ok
  have h := step 36 1086 441 924 h c26_ok
  have h := step 43 1122 472 607 h c27_ok
  have h := step 64 1165 503 514 h c28_ok
  have h := step 64 1229 511 14 h c29_ok
  have h := step 32 1293 514 31 h c30_ok
  have h := step 35 1325 545 450 h c31_ok
  have h := step 30 1360 575 702 h c32_ok
  have h := step 64 1390 606 189 h c33_ok
  have h := step 36 1454 633 971 h c34_ok
  have hlast := h 1489 (by omega)
  have hzero : multiLits.get 9 1489 = 0 := by decide +kernel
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

end OMA.E107H3R1H1R2H1R1H1

open OMA.E107H3R1H1R2H1R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R2_H1_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R2_H1_R1.H1]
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

