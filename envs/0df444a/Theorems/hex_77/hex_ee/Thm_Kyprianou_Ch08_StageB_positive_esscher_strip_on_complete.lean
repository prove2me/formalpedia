-- Prove2me | Theorems.hex_77.hex_ee.Thm_Kyprianou_Ch08_StageB_positive_esscher_strip_on_complete
-- name    : Kyprianou.Ch08.StageB.positive_esscher_strip_on_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:52.637957+00:00
-- url     : https://prove2.me/theorems/77eefea8-519a-5a2a-93c3-3e46fe91183b
-- title:
--   Actual downward overshoot transform in the convergence strip
-- statement:
--   The actual downward Esscher payoff satisfies the scale transform when the argument is below the largest Laplace root and the calendar discount exceeds the exponent.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_42.hex_4e.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_density_martingale
import Theorems.hex_d2.hex_16.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_bounded_stop_balance
import Theorems.hex_db.hex_a3.Thm_Kyprianou_Ch08_StageB_source_halfline_exponential_occupation
import Theorems.hex_5f.hex_9e.Thm_Kyprianou_Ch08_StageB_one_sided_exponential_terminal_limit
import Theorems.hex_93.hex_a8.Thm_Kyprianou_Ch08_StageB_actual_down_overshoot_clock
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.positive_esscher_strip_on_complete (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x c p : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hψc : ψ c < p) (hφc : c < Phi ψ p) :
    Integrable (downEsscherPayoff D.X p c x) P ∧
    (∫ w, downEsscherPayoff D.X p c x w ∂P) =
      Real.exp (c*x) * (1 + (p-ψ c) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y) -
      (p-ψ c)/(Phi ψ p-c)*W p x := by sorry
