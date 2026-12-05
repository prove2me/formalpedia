-- Prove2me | Theorems.hex_a5.hex_39.Thm_GlobalTheory_SaturationClosed_continuous_adjEnt
-- name    : GlobalTheory.SaturationClosed.continuous_adjEnt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:49:35.052901+00:00
-- url     : https://prove2.me/theorems/a5393e1e-d20a-58a7-8268-3af6c2a334e6
-- title:
--   Saturation Closed: continuous adj Ent
-- statement:
--   The Saturation Closed construction uses the continuous adj Ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNotMemChartBallSaturation.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNotMemChartBallSaturation.lean#L73-L76

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_ad.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNotMemChartBallSaturation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.SaturationClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.SaturationClosed.continuous_adjEnt {α : Type} [TopologicalSpace α] {Ψ : Finset (E →+* ℂ)} {f g : α → Frame Ψ r}
    (hf : Continuous f) (hg : Continuous g) (τ : Ψ) (a c : Fin r) :
    Continuous fun p => adjEnt (f p) (g p) τ a c := by sorry
