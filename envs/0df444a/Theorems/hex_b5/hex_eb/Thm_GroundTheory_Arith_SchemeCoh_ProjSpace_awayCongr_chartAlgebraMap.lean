-- Prove2me | Theorems.hex_b5.hex_eb.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayCongr_chartAlgebraMap
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.awayCongr_chartAlgebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:01:59.805049+00:00
-- url     : https://prove2.me/theorems/b5eb4ee3-3d75-419e-96ac-b46da2071344
-- title:
--   Proj Space: away Congr chart Algebra Map
-- statement:
--   The Proj Space construction uses the away Congr chart Algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjBaseChange.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjBaseChange.lean#L80-L83

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_cb.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChange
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
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.awayCongr_chartAlgebraMap {s t : MvPolynomial (Fin (n + 1)) B} (h : s = t) (b : B) :
    awayCongr B n h (chartAlgebraMap B s b) = chartAlgebraMap B t b := by sorry
