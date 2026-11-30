-- Prove2me | Theorems.hex_56.hex_52.Thm_GlobalTheory_SgGrowth_measure_ballS_le
-- name    : GlobalTheory.SgGrowth.measure_ballS_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:51:01.814717+00:00
-- url     : https://prove2.me/theorems/5652eec3-e560-510e-a618-eb82132454de
-- title:
--   Sg Growth: measure ball S le
-- statement:
--   The Sg Growth construction uses the measure ball S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroup.lean#L197-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroup.lean#L197-L217

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
attribute [local instance] isAddHaarMeasure_volume_Mt

theorem GlobalTheory.SgGrowth.measure_ballS_le {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)}
    (hμ : IsHaarOn S μ) {R : ℝ} (hR : 0 ≤ R) :
    μ (ballS S R) ≤ ENNReal.ofReal ((5 / 4 * R) ^ Module.finrank ℝ (Mt k r)) *
      (volume (Metric.ball (0 : Mt k r) 1) / volume (nbhdU k r) * μ (ballS S 2)) := by sorry
