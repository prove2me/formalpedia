-- Prove2me | Theorems.hex_9f.hex_c9.Thm_GlobalTheory_ProductChart_lintegral_le_of_balls
-- name    : GlobalTheory.ProductChart.lintegral_le_of_balls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:18:59.858762+00:00
-- url     : https://prove2.me/theorems/9fc9a3eb-fc38-5aec-87b3-44a95461cfd2
-- title:
--   Product Chart: lintegral le of balls
-- statement:
--   The Product Chart construction uses the lintegral le of balls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L18-L65

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open Metric Set Filter Topology
open scoped ENNReal

theorem GlobalTheory.ProductChart.lintegral_le_of_balls {N : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (Θ : EuclideanSpace ℝ (Fin N) → Y) (U : Set (EuclideanSpace ℝ (Fin N))) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hU : IsOpen U) (hΘ : Continuous Θ) (hinj : InjOn Θ U)
    (hb : ∀ t ∈ U, ∀ a : ℝ≥0∞, a < 1 →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), a * volume (closedBall t r) ≤ K * μ (Θ '' closedBall t r))
    (Φ : Y → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ t in U, Φ (Θ t) ≤ K * ∫⁻ y in Θ '' U, Φ y ∂μ := by sorry
