-- Prove2me | Theorems.hex_58.hex_d5.Thm_Kyprianou_Ch07_unitBandEndpointNegativeKernelBookkeepingV1
-- name    : Kyprianou.Ch07.unitBandEndpointNegativeKernelBookkeepingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:56:31.639956+00:00
-- url     : https://prove2.me/theorems/58d5fc25-e843-5020-a17b-dbf921620820
-- title:
--   Exact negative kernel bookkeeping for endpoint centring
-- statement:
--   For the unit-band restriction with added endpoint atoms, the reflected negative truncated kernel equals the original truncated kernel plus the negative centring atom times the truncation level. The original unit negative second moment is finite, controls the truncated kernel above and below, and if it vanishes then unbounded variation forces infinite positive first moment.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.unitBandEndpointNegativeKernelBookkeepingV1 (Pi : Measure ℝ) (Kp Kn : NNReal)
    (hSq : (∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂Pi) < ⊤)
    (hUV : ¬ ((∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤)) :
    let Pi' := Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1)
    let PiD := Pi'.map (fun z : ℝ => -z)
    let B (t : ℝ) := ∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂Pi
    B 1 < ⊤ ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiD) = B t + (Kn:ENNReal)*ENNReal.ofReal t ∧
      ENNReal.ofReal t * B 1 ≤ B t ∧ B t ≤ B 1) ∧
    (B 1 = 0 → (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤) := by sorry
