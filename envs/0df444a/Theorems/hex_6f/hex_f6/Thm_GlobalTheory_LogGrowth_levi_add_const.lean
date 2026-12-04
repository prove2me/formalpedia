-- Prove2me | Theorems.hex_6f.hex_f6.Thm_GlobalTheory_LogGrowth_levi_add_const
-- name    : GlobalTheory.LogGrowth.levi_add_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:46:31.684549+00:00
-- url     : https://prove2.me/theorems/6ff659ca-f9b3-5be0-99aa-23befcf732d7
-- title:
--   Log Growth: levi add const
-- statement:
--   The Log Growth construction uses the levi add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedExtensionEtaleSteinLogGrowthWeight.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedExtensionEtaleSteinLogGrowthWeight.lean#L38-L43

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_31.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffHoloSmoothDbarFormulaStatement
import Definitions.hex_4c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExtensionEtaleSteinSqIntegrableStatement
import Definitions.hex_e5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoloLimitIncreasingWeightsStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExtensionEtaleSteinLogGrowthWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.LogGrowth
noncomputable section

theorem GlobalTheory.LogGrowth.levi_add_const {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n) (f : M → ℝ) (c : ℝ)
    (hf : SmoothR n z f) (x : M) (ξ : Fin n → ℂ) :
    Levi n z (fun y => f y + c) x ξ = Levi n z f x ξ := by sorry
