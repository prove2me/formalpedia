-- Prove2me | Theorems.hex_ac.hex_38.Thm_HaagEntropic_eq_31
-- name    : HaagEntropic.eq_31
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:20.305852+00:00
-- url     : https://prove2.me/theorems/ac38728e-5436-563c-b3d1-ff907d1604f2
-- title:
--   Eq. (31) — $A_{m,n},B_{m,n},D_m,C_n$ are commuting type I factors generating $B(H)$
-- statement:
--   In the setting of Section 4, for all $m\le n<\infty$ the four algebras $A_{m,n}$, $B_{m,n}$, $D_m$ (finite type I factors) and $C_n$ (a type I factor) commute pairwise and jointly generate $B(H)$:
--   $$A_{m,n}\vee B_{m,n}\vee C_n\vee D_m=B(H).$$
--
--   Differences from the source:
--   - reading: finite-dimensional matrix algebras A_n, B_n (p. 10; 'finite matrix algebras', p. 2) → unital *-subalgebras of B(H) spanned by a system of k × k matrix units e_ij (k ≥ 1, linearly independent) with Σ_i e_ii = 1 (full matrix algebras M_k(ℂ), k ≥ 1; this forces H ≠ 0); reason: the paper treats A_n, D_n, A_{m,n} as finite type I factors (pp. 3, 10) and uses that A_m is a factor in (30), (38); unital because A_n ⊂ A is approximating B(H) with A ∨ B = B(H)
--   - encoding: commuting von Neumann algebras A = ⋁_n A_n, B = ⋁_n B_n with A ∨ B = B(H) → every A_m commutes with every B_n, A := (⋃_n A_n)″, B := (⋃_n B_n)″, and the commutant of ⋃A_n ∪ ⋃B_n is ℂ1; reason: A and B commute iff their generators do; A ∨ B = B(H) iff (A ∪ B)′ = ℂ1 by the double commutant theorem; same instances
--   - encoding: type I factor (C_n) → a factor with a minimal projection; reason: a factor is of type I iff it has a minimal (abelian) projection; same instances
--   - encoding: jointly generate B(H) → the commutant of A_{m,n} ∪ B_{m,n} ∪ C_n ∪ D_m is ℂ1; reason: double commutant theorem
-- source:
--   arXiv:2609.13550v2, Eq. (31), p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_9d.hex_ab.Def_HaagEntropic_Setting

/-!
Eq. (31) of Liu and van Luijk, arXiv:2609.13550v2, p. 10.
-/

namespace HaagEntropic

/-- Eq. (31) (p. 10): in the setting of Section 4, for all `m ≤ n`, `A_{m,n}`, `B_{m,n}`, `D_m`
are finite type I factors and `C_n` is a type I factor, the four algebras commute pairwise, and
they jointly generate `B(H)`: `A_{m,n} ∨ B_{m,n} ∨ C_n ∨ D_m = B(H)`. -/
theorem eq_31 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hAB : IsHaagSetting A B) (m n : ℕ) (hmn : m ≤ n) :
    IsFiniteTypeIFactor (Amn A m n) ∧ IsFiniteTypeIFactor (Amn B m n) ∧
      IsFiniteTypeIFactor (Dn A B m) ∧ IsTypeIFactor (Cn A B n) ∧
      (∀ x ∈ Amn A m n, ∀ y ∈ Amn B m n, x * y = y * x) ∧
      (∀ x ∈ Amn A m n, ∀ y ∈ Cn A B n, x * y = y * x) ∧
      (∀ x ∈ Amn A m n, ∀ y ∈ Dn A B m, x * y = y * x) ∧
      (∀ x ∈ Amn B m n, ∀ y ∈ Cn A B n, x * y = y * x) ∧
      (∀ x ∈ Amn B m n, ∀ y ∈ Dn A B m, x * y = y * x) ∧
      (∀ x ∈ Cn A B n, ∀ y ∈ Dn A B m, x * y = y * x) ∧
      GeneratesAll (Amn A m n ∪ Amn B m n ∪ Cn A B n ∪ Dn A B m) := by sorry

end HaagEntropic
