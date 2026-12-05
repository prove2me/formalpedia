-- Prove2me | Theorems.hex_a9.hex_24.Thm_WeilConjectures_PoincareDuality_FundSucc_shriek_shriekGenMap_iso
-- name    : WeilConjectures.PoincareDuality.FundSucc.shriek_shriekGenMap_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:13.85876+00:00
-- url     : https://prove2.me/theorems/a924cecf-340d-5325-9fa9-c31fc301711c
-- title:
--   Extension by zero of a map of generator sheaves, as an isomorphism
-- statement:
--   The identification of `shriek_shriekGenMap` is given by an isomorphism of generator sheaves.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.PoincareDuality.FundSucc.shriek_shriekGenMap_iso {X T T' : Scheme.{0}} (g : T ⟶ X) [AlgebraicGeometry.Etale g]
    (h : T' ⟶ T) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ∃ (I : (shriek g).obj (shriekGen ℓ (h ≫ 𝟙 T) ν) ≅ shriekGen ℓ (h ≫ g) ν)
      (J : shriekGen ℓ g ν ≅ (shriek g).obj (shriekGen ℓ (𝟙 T) ν)),
      (shriek g).map (shriekGenMap ℓ (𝟙 T) h ν) = I.hom ≫ shriekGenMap ℓ g h ν ≫ J.hom := by sorry
