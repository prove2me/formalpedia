-- Prove2me | Theorems.hex_c4.hex_f6.Thm_Kyprianou_Ch05_levyDiscountedHitAfterStopIntegralV1
-- name    : Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:30:51.181298+00:00
-- url     : https://prove2.me/theorems/c4f61b8a-44d1-5ae3-8540-eaf0c52426fe
-- title:
--   Strong Markov integral for discounted future hitting after an extended stop
-- statement:
--   Strong Markov factorisation of discounted strictly-future hitting payoffs on the event that an extended stopping time is finite.
-- source:
--   Kyprianou (2006), Chapter 3; Bretagnolle (1971), Theorem 3

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    let μ := P.restrict {w | τ w ≠ ⊤}
    let s := fun w => (τ w).untopD 0
    let H := fun z : ℝ => ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P
    (∫⁻ w, ⨆ t : Ioi (s w),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂μ) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(s w : ℝ))) * H (x - X (s w) w) ∂μ := by sorry
