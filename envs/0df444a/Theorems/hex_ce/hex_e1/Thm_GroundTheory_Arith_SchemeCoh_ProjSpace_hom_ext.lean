-- Prove2me | Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.hom_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:09.222985+00:00
-- url     : https://prove2.me/theorems/cee12746-e1fa-55fd-8d61-9b33f75d8421
-- title:
--   Proj Space: hom ext
-- statement:
--   The Proj Space construction uses the hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowProduct.lean#L134-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowProduct.lean#L134-L146

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A]
variable {A}

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.hom_ext : (k : ℕ) → (n : Fin (k + 1) → ℕ) → {T : Scheme.{u}} → (f g : T ⟶ MP A k n) →
    (∀ i, f ≫ pr A k n i = g ≫ pr A k n i) → f = g
  := by sorry
