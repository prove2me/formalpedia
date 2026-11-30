-- Prove2me | Theorems.hex_54.hex_3c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isInvertibleSheaf_twistingSheaf
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.isInvertibleSheaf_twistingSheaf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:05.577793+00:00
-- url     : https://prove2.me/theorems/543c8791-7540-5284-bd4a-4b7a5f925228
-- title:
--   Proj Space: is Invertible Sheaf twisting Sheaf
-- statement:
--   The Proj Space construction uses the is Invertible Sheaf twisting Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L278-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L278-L282

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
open ProjTwist
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.isInvertibleSheaf_twistingSheaf (k : ℤ) :
    IsInvertibleSheaf (twistingSheaf (grading A n) k) := by sorry
