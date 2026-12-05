-- Prove2me | Theorems.hex_99.hex_9c.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_allBC_of_affine
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_of_affine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:02.010439+00:00
-- url     : https://prove2.me/theorems/999c4a5a-4cdf-5428-8bc3-d16935e39229
-- title:
--   Finite étaleness descends to a finitely generated subalgebra (affine base)
-- statement:
--   The statement of `exists_fg_allBC_global` for $Z=\operatorname{Spec}R$ with $R$ of finite type over $R_0$.
-- source:
--   EGA IV₃, 8.10.5 (x) and EGA IV₄, 17.7.8 (ii); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.LimitDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_of_affine [IsNoetherianRing R₀] (R : Type u) [CommRing R]
    [Algebra R₀ R] [Algebra.FiniteType R₀ R] {W : Scheme.{u}} (h : W ⟶ Spec (CommRingCat.of R))
    [QuasiCompact h] [QuasiSeparated h] [LocallyOfFiniteType h]
    (hB : AllBC FinEt h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] B))))) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      AllBC FinEt h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] T')))) := by sorry
