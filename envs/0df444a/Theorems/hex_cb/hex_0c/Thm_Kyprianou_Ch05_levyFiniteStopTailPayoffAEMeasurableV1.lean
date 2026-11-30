-- Prove2me | Theorems.hex_cb.hex_0c.Thm_Kyprianou_Ch05_levyFiniteStopTailPayoffAEMeasurableV1
-- name    : Kyprianou.Ch05.levyFiniteStopTailPayoffAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:27:46.400941+00:00
-- url     : https://prove2.me/theorems/cb0cb283-db6f-5b44-8831-bc2c775a42e3
-- title:
--   The discounted positive hitting payoff after a finite stopping time is almost surely measurable.
-- statement:
--   The discounted positive hitting payoff after a finite stopping time is almost surely measurable.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyFiniteStopTailPayoffAEMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (hf : ∀ w, τ w ≠ ⊤) (x : ℝ)
    :
    AEMeasurable (fun w => ⨆ t : Ioi ((τ w).untopD 0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) P := by sorry
