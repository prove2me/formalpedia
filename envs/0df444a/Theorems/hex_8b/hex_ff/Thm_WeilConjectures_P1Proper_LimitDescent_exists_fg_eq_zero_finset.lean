-- Prove2me | Theorems.hex_8b.hex_ff.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_eq_zero_finset
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_eq_zero_finset
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:59.35615+00:00
-- url     : https://prove2.me/theorems/8bff46a2-6958-51b5-a0f9-af51aedd9aa6
-- title:
--   Vanishing of finitely many elements descends to a finitely generated subalgebra
-- statement:
--   Let $T\subseteq B$ be finitely generated and $x_i\in(R\otimes_{R_0}T)\otimes_RM$ ($i\in s$, finite) whose images in $(R\otimes_{R_0}B)\otimes_RM$ vanish. Then they vanish already over some finitely generated $T'\supseteq T$.
-- source:
--   Auxiliary lemma of this formalization (limits of algebras, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.LimitDescent
open TensorProduct
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_eq_zero_finset (M : Type u) [AddCommGroup M] [Module R M] [Module R₀ M]
    [IsScalarTower R₀ R M] {T : Subalgebra R₀ B} (hT : T.FG) {ι : Type*} (s : Finset ι)
    (x : ι → (R ⊗[R₀] T) ⊗[R] M)
    (hx : ∀ i ∈ s, LinearMap.rTensor M (rmap (R := R) T.val).toLinearMap (x i) = 0) :
    ∃ (T' : Subalgebra R₀ B) (h : T ≤ T'), T'.FG ∧ ∀ i ∈ s,
      LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion h)).toLinearMap (x i) = 0 := by sorry
