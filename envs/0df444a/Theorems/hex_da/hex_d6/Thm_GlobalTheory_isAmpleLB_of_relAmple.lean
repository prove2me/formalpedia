-- Prove2me | Theorems.hex_da.hex_d6.Thm_GlobalTheory_isAmpleLB_of_relAmple
-- name    : GlobalTheory.isAmpleLB_of_relAmple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:07:59.384901+00:00
-- url     : https://prove2.me/theorems/dad6e8e2-664c-54ea-8268-be48b8c57486
-- title:
--   Global Theory: is Ample LB of rel Ample
-- statement:
--   The Global Theory construction uses the is Ample LB of rel Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L240-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L240-L245

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}

theorem GlobalTheory.isAmpleLB_of_relAmple {S : Scheme.{0}} (A : Over S) {L : LB A.left} (hL : L.IsLB) (h : RelAmple A L)
    (U : S.Opens) (hU : IsAffineOpen U) : IsAmpleLB (L.pull (A.hom ⁻¹ᵁ U).ι) := by sorry
