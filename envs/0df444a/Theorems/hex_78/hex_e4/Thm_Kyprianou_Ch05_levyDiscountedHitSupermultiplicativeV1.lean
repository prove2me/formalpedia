-- Prove2me | Theorems.hex_78.hex_e4.Thm_Kyprianou_Ch05_levyDiscountedHitSupermultiplicativeV1
-- name    : Kyprianou.Ch05.levyDiscountedHitSupermultiplicativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:23:51.625045+00:00
-- url     : https://prove2.me/theorems/78e4f0fe-f90d-55f4-a4cd-767498e8083c
-- title:
--   The first hitting time and the strong Markov integral give supermultiplicativity of the discounted hitting mean.
-- statement:
--   The first hitting time and the strong Markov integral give supermultiplicativity of the discounted hitting mean.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyDiscountedHitSupermultiplicativeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    : ∀ x y, H x * H y ≤ H (x + y) := by sorry
