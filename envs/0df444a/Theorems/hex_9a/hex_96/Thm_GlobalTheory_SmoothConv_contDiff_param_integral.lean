-- Prove2me | Theorems.hex_9a.hex_96.Thm_GlobalTheory_SmoothConv_contDiff_param_integral
-- name    : GlobalTheory.SmoothConv.contDiff_param_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:27.814132+00:00
-- url     : https://prove2.me/theorems/9a96a66e-fe23-56f4-b4e0-6a5f592a3fdd
-- title:
--   Smooth Conv: cont Diff param integral
-- statement:
--   The Smooth Conv construction uses the cont Diff param integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L15-L47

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

theorem GlobalTheory.SmoothConv.contDiff_param_integral {X E P : Type} [MeasurableSpace X] (μ : Measure X) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {e : X → E} (he : MeasurableEmbedding e) {f : X → ℂ} (hf : Integrable f μ) {K : Set E}
    (hK : IsCompact K) (hfK : ∀ x, e x ∉ K → f x = 0) {Φ : P × E → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ fun p => ∫ x, f x * Φ (p, e x) ∂μ := by sorry
