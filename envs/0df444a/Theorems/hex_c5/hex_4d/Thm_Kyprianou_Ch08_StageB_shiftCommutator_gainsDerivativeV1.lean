-- Prove2me | Theorems.hex_c5.hex_4d.Thm_Kyprianou_Ch08_StageB_shiftCommutator_gainsDerivativeV1
-- name    : Kyprianou.Ch08.StageB.shiftCommutator_gainsDerivativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:32:40.156822+00:00
-- url     : https://prove2.me/theorems/c54df3ef-4738-58f3-b660-d6853da42dfb
-- title:
--   An arbitrary-order gain for causal convolution commutators
-- statement:
--   For a cutoff with bounded derivatives through order n+1 and an input with bounded derivatives through order n, the causal convolution commutator is continuously differentiable through order n+1 under integrable weighted-kernel hypotheses.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_59.hex_5f.Thm_Kyprianou_Ch08_StageB_causalCommutator_hasContinuousDerivV1
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

open Kyprianou.Ch08.StageB
open scoped ContDiff

theorem Kyprianou.Ch08.StageB.shiftCommutator_gainsDerivativeV1 (H : ℝ → ℝ) (hH : Integrable H volume) (hHm : Measurable H)
    (hHz : ∀ z ≤ 0, H z = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWeighted : ContinuousAt (fun x : ℝ => x * H x) 0)
    (hWI : Integrable (fun x : ℝ => x * deriv H x) volume)
    (n : ℕ) (χ u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hχ : ContDiff ℝ ((n : ℕ∞ω) + 1) χ) (hu : ContDiff ℝ n u)
    (hχbd : ∀ k ≤ n+1, ∀ x, ‖iteratedDeriv k χ x‖ ≤ C)
    (hubd : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k u x‖ ≤ C) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) (fun x : ℝ => ∫ t : ℝ, H t * (χ x - χ (x-t)) * u (x-t)) := by sorry
