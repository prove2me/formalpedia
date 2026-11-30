-- Prove2me | Theorems.hex_9a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitRegularOfMeanTendstoOneV1
-- name    : Kyprianou.Ch05.levyCountableHitRegularOfMeanTendstoOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:36:02.097293+00:00
-- url     : https://prove2.me/theorems/9ab31cae-096d-54f0-833b-d082d662c682
-- title:
--   Hitting means tending to one force countable-set regularity
-- statement:
--   The measurable countable supremum of singleton discounted hitting payoffs is at most one and its mean dominates each singleton mean. The limit one forces the countable payoff to be one almost surely, equivalent to regularity.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyCountableHitRegularOfMeanTendstoOneV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hlim : Tendsto (fun n => (H (y n)).toReal) atTop (nhds 1)) :
    P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 1 := by sorry
