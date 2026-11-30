-- Prove2me | Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch06_Bridges_exponentialJointKernelTransportV2
-- name    : Kyprianou.Ch06.Bridges.exponentialJointKernelTransportV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:40:36.998133+00:00
-- url     : https://prove2.me/theorems/5a3a0194-ecb4-5309-9dcf-450ee25f329f
-- title:
--   Transport of exponential-time Lévy kernel and its spatial restrictions
-- statement:
--   Push forward the positive-time product law weighted by exp(-pr)/r. Tonelli gives finite truncated first moment; the pointwise complex exponential bound gives integrable jump kernels. The zero-axis mass vanishes by Fubini. Restriction to a spatial Borel set is an indicator before pushforward, and density transport and Fubini give the exact signed integral.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Construct the signed exponential-time joint kernel from a jointly measurable process. -/
theorem Kyprianou.Ch06.Bridges.exponentialJointKernelTransportV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Y : Real → Omega → Real)
    (p : Real) (hp : 0 < p)
    (hy : Measurable (fun q : Real × Omega => Y q.1 q.2))
    (hzero : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | Y r w = 0} = 0)
    (hsmall : (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
      ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |Y r w|)) ∂P ∂volume) < ⊤)
    :
    ∃ J : Measure (NNReal × Real),
      J {z | z.2 = 0} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ (v t : Real) (S : Set Real), MeasurableSet S →
        (∫ z, Complex.exp (Complex.I *
          (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J.restrict {z | z.2 ∈ S}) =
        ∫ r in Ioi (0 : Real), ∫ w,
          {w | Y r w ∈ S}.indicator (fun w =>
            (Complex.exp (Complex.I * (↑(v*r+t*Y r w) : Complex))-1) *
              Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) := by
  sorry
