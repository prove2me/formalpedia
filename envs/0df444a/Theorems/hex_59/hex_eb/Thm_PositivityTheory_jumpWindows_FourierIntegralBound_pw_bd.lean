-- Prove2me | Theorems.hex_59.hex_eb.Thm_PositivityTheory_jumpWindows_FourierIntegralBound_pw_bd
-- name    : PositivityTheory.jumpWindows.FourierIntegralBound.pw_bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:26:53.636821+00:00
-- url     : https://prove2.me/theorems/59eb4f30-fee4-51d5-b7fc-f243edca21fd
-- title:
--   Fourier Integral Bound: pw bd
-- statement:
--   The Fourier Integral Bound construction uses the pw bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean#L91-L108

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_3e.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementC
import Definitions.hex_c4.hex_42.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FourierIntegralBound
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
open PositivityTheory.jumpWindows.FourierIntegralBound
open Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PositivityTheory.jumpWindows.FourierIntegralBound.pw_bd (μ : Measure V) [μ.IsAddHaarMeasure] (β : V →L[ℝ] V →L[ℝ] ℝ) {F : V → X}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (n : ℕ) :
    ∃ B : ℝ, ∀ v y, |β v y| ^ n * ‖FT μ β F y‖ ≤ ‖v‖ ^ n * B := by sorry
