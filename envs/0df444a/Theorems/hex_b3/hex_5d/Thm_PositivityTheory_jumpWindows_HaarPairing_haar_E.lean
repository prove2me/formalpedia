-- Prove2me | Theorems.hex_b3.hex_5d.Thm_PositivityTheory_jumpWindows_HaarPairing_haar_E
-- name    : PositivityTheory.jumpWindows.HaarPairing.haar_E
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:11.543003+00:00
-- url     : https://prove2.me/theorems/b35df80a-b29d-55be-b06e-7acbd228e8e2
-- title:
--   Haar Pairing: haar E
-- statement:
--   The Haar Pairing construction uses the haar E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean#L27-L38

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a2.hex_e6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_HaarPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.HaarPairing
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap

theorem PositivityTheory.jumpWindows.HaarPairing.haar_E {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {d : ℕ}
    (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ c : NNReal, c ≠ 0 ∧ ∀ h : EuclideanSpace ℝ (Fin d) → ℂ,
      ∫ x, h (e x) ∂μ = ((c : ℝ) : ℂ) * ∫ z, h z := by sorry
