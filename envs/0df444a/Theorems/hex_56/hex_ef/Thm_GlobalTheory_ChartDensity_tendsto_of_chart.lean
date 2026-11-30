-- Prove2me | Theorems.hex_56.hex_ef.Thm_GlobalTheory_ChartDensity_tendsto_of_chart
-- name    : GlobalTheory.ChartDensity.tendsto_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:43:58.872826+00:00
-- url     : https://prove2.me/theorems/56efb292-e13b-5778-8dcf-8b727cdbbc82
-- title:
--   Chart Density: tendsto of chart
-- statement:
--   The Chart Density construction uses the tendsto of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L148-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L148-L203

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.ChartDensity.tendsto_of_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (l : Measure V) [l.IsAddHaarMeasure] (μ : Measure X) (e : V → X) (he : Continuous e)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hi : Set.InjOn e (Metric.ball 0 δ₀)) {c : ℝ≥0∞} (hct : c ≠ ⊤)
    (hc : Tendsto (fun r : ℝ => μ (e '' Metric.ball 0 r) / l (Metric.ball 0 r)) (𝓝[>] 0) (𝓝 c))
    (H : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ x : V, ‖x‖ < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ (e '' Metric.ball x ((1 - ε) * r)) ≤ μ (e '' Metric.ball 0 r) ∧
        μ (e '' Metric.ball 0 r) ≤ μ (e '' Metric.ball x ((1 + ε) * r)))
    (L : E ≃L[ℝ] V) (f : ℝ → ℝ≥0∞)
    (hf : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ (e '' (L '' Metric.ball 0 ((1 - ε) * r))) ≤ f r ∧ f r ≤ μ (e '' (L '' Metric.ball 0 ((1 + ε) * r)))) :
    Tendsto (fun r : ℝ => f r / l (L '' Metric.ball 0 r)) (𝓝[>] 0) (𝓝 c) := by sorry
