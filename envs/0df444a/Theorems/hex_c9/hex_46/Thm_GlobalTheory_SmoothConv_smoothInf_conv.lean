-- Prove2me | Theorems.hex_c9.hex_46.Thm_GlobalTheory_SmoothConv_smoothInf_conv
-- name    : GlobalTheory.SmoothConv.smoothInf_conv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:30.593216+00:00
-- url     : https://prove2.me/theorems/c9468f01-07f7-5a99-b4e4-adf9dc46bec8
-- title:
--   Smooth Conv: smooth Inf conv
-- statement:
--   The Smooth Conv construction uses the smooth Inf conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L284-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L284-L321

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable (I : AutInst)

theorem GlobalTheory.SmoothConv.smoothInf_conv {a F : I.Ginf → ℂ} (ha : SmoothInf I a) (hc : HasCompactSupport a)
    (hF : LocallyIntegrable F (muInf I)) :
    SmoothInf I (fun y => ∫ g, F g * a (y⁻¹ * g) ∂(muInf I)) := by sorry
