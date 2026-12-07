-- Prove2me | Theorems.hex_51.hex_7c.Thm_Kyprianou_Ch07_positiveDriftForcesEndpointKernelControlV1
-- name    : Kyprianou.Ch07.positiveDriftForcesEndpointKernelControlV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:58:10.083898+00:00
-- url     : https://prove2.me/theorems/517c8641-9e1d-52d6-a6db-5c784f3cf359
-- title:
--   Positive ascending drift forces uniform endpoint kernel control
-- statement:
--   Under the positive ascending drift moment comparisons, the original negative quadratic moment cannot vanish, and the reflected centred negative kernel is bounded uniformly by a positive finite constant times the original kernel.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.positiveDriftForcesEndpointKernelControlV1 (Pi PiPos PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ)
    (d : ℝ) (c C Kn : NNReal) (hd : 0 < d) (hc : 0 < c)
    (hm : Measurable Aminus)
    (hDom : Pi.restrict (Ioc 0 1) ≤ PiPos.restrict (Ioc 0 1))
    (hA : ∀ t : ℝ, t ∈ Ioc 0 1 → d ≤ Aplus t ∧ 0 < Aminus t)
    (hDown : ∀ t : ℝ, t ∈ Ioc 0 1 →
      ENNReal.ofReal (Aminus t) ≤ (C : ENNReal) *
        (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg))
    (hUp : (c : ENNReal) * (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos)
      ≤ ENNReal.ofReal (Aplus 1))
    (B : ℝ → ENNReal) (hBfin : B 1 < ⊤)
    (hKernel : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiNeg) = B t + (Kn:ENNReal)*ENNReal.ofReal t ∧
      ENNReal.ofReal t * B 1 ≤ B t ∧ B t ≤ B 1)
    (hZero : B 1 = 0 → (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤) :
    ∃ D : NNReal, 0 < D ∧ ∀ t : ℝ, t ∈ Ioc 0 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiNeg) ≤ (D:ENNReal)*B t := by sorry
