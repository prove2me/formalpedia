-- Prove2me | Theorems.hex_a6.hex_94.Thm_Kyprianou_Ch08_StageB_source_tilted_two_sided_bounded_balance
-- name    : Kyprianou.Ch08.StageB.source_tilted_two_sided_bounded_balance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:37:17.131266+00:00
-- url     : https://prove2.me/theorems/a694997d-2b8f-5cb2-9008-85ebd5be7e6c
-- title:
--   Finite-horizon tilted exponential balance at the two-sided exit
-- statement:
--   The exact source surplus stopped at a finite horizon or strict two-sided exit obeys a discount and real tilt balance with the corresponding pre-exit occupation integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5a.hex_b7.Thm_Kyprianou_Ch08_StageB_source_real_tilt_density_martingale
import Theorems.hex_36.hex_b6.Thm_Kyprianou_Ch08_StageB_bounded_stopped_martingale_exponential_weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_tilted_two_sided_bounded_balance (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q θ r b : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P)
    (n : ℝ≥0)
    (hτ : MeasureTheory.IsStoppingTime F (fun w => min (tauMinus (shifted D.X r) 0 w)
      (tauPlus (shifted D.X r) b w))) :
    let τ := fun w => min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w)
    let ρ := fun w => (min (τ w) (n : WithTop ℝ≥0)).untopD 0
    let V := fun (s : ℝ≥0) w => Real.exp (-q * (s : ℝ) + θ * (r + D.X s w))
    (∫ w, V (ρ w) w ∂P) =
      Real.exp (θ * r) + (ψ θ - q) * ∫ s in (0 : ℝ)..(n : ℝ),
        ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w}, V s.toNNReal w ∂P := by sorry
