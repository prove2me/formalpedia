-- Prove2me | Theorems.hex_b6.hex_b7.Thm_Kyprianou_Ch05_levyRegularOfDiscountedHitMeansOneV1
-- name    : Kyprianou.Ch05.levyRegularOfDiscountedHitMeansOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:19:55.42767+00:00
-- url     : https://prove2.me/theorems/b6b7d593-0980-54ef-8e64-8420c6d813fd
-- title:
--   Discounted hitting means tending to one imply countable-set regularity
-- statement:
--   The pointwise supremum of the bounded discounted hitting payoffs has mean one, hence is one almost surely. The supremum-one characterization gives regularity.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyRegularOfDiscountedHitMeansOneV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (hlim : Tendsto (fun n => (H (y n)).toReal) atTop (nhds 1)) :
    P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 1 := by sorry
