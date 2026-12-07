-- Prove2me | Theorems.hex_b2.hex_c7.Thm_Kyprianou_Ch10_Grey_weighted_integral_of_compensated_laplace_kernel
-- name    : Kyprianou.Ch10.Grey.weighted_integral_of_compensated_laplace_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:43:53.615767+00:00
-- url     : https://prove2.me/theorems/b2c7da93-a9ef-58f5-8f8c-04bf45196e8a
-- title:
--   The weighted compensated integral is a linear combination of Laplace transforms
-- statement:
--   Multiply out the squared exponential weight. The zero and infinite states contribute zero before reweighting.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.weighted_integral_of_compensated_laplace_kernel
    (μ : Measure Mass) [IsFiniteMeasure μ] (c : Mass) (q : Time) :
    let E := fun (a : Time) (z : Mass) => (expNegMass a z).toReal
    let W := fun z : Mass => Real.toNNReal ((E 0 z - E 1 z)^2)
    let G := fun z : Mass =>
      if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2
    let L := fun a : Time => ∫ z, E a z ∂μ
    (∫ z, G z ∂(c • μ.withDensity fun w => (W w : Mass))) =
      c.toReal * (L q - L 0 + (q:ℝ)*(L 0 - L 1)) := by sorry
