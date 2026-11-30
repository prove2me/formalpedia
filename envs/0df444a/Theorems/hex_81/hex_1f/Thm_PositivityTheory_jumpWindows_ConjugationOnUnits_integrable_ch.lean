-- Prove2me | Theorems.hex_81.hex_1f.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_integrable_ch
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.integrable_ch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:04.243618+00:00
-- url     : https://prove2.me/theorems/811f7baf-223b-59f1-9a0b-3724d915820a
-- title:
--   Conjugation On Units: integrable ch
-- statement:
--   The Conjugation On Units construction uses the integrable ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L229-L232

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {V P X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] (β : V →L[ℝ] V →L[ℝ] ℝ)

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.integrable_ch {F : V → X} (hF : Continuous F) (hc : HasCompactSupport F) (y : V) :
    Integrable (fun x => Complex.exp (-(β x y : ℝ) * Complex.I) • F x) μ := by sorry
