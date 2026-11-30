-- Prove2me | Theorems.hex_a9.hex_b3.Thm_Kyprianou_Ch06_WorkerC_identifyDriftFromInverseSlope
-- name    : Kyprianou.Ch06.WorkerC.identifyDriftFromInverseSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:24:19.544965+00:00
-- url     : https://prove2.me/theorems/a9b3f046-8591-5d4f-9e8f-716c6226cb00
-- title:
--   Identify killed inverse-clock drift from its almost sure small-time slope
-- statement:
--   For an extended nonnegative random clock with a killed Laplace exponent and an almost sure finite initial interval, its almost sure small-time slope equals the drift by dominated convergence along reciprocal Laplace parameters.
-- source:
--   Kyprianou (2006), Corollary 6.11

import Theorems.hex_7e.hex_d4.Thm_Kyprianou_Ch06_WorkerC_nnrealKilledExponentSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.identifyDriftFromInverseSlope {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : NNReal → Ω → WithTop NNReal)
    (a k d : NNReal) (ν : Measure NNReal)
    (hMeas : ∀ t, Measurable (T t))
    (hInt : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : ℝ)) ∂ν) < ⊤)
    (hExp : ∀ s q : NNReal,
      (∫ w, if T s w = ⊤ then (0 : ℝ) else
        Real.exp (-(q : ℝ) * (T s w).untopD 0) ∂P) =
      Real.exp (-(s : ℝ) * ((k : ℝ) + (d : ℝ) * (q : ℝ) +
        (∫⁻ y : NNReal, ENNReal.ofReal
          (1 - Real.exp (-(q : ℝ) * (y : ℝ))) ∂ν).toReal)))
    (hSlope : ∀ᵐ w ∂P, (∃ δ : NNReal, 0 < δ ∧
      ∀ s : NNReal, s < δ → T s w ≠ ⊤) ∧
      Tendsto (fun t => (T t w).untopD 0 / t)
        (𝓝[Set.Ioi 0] 0) (𝓝 a)) :
    d = a := by
  sorry
