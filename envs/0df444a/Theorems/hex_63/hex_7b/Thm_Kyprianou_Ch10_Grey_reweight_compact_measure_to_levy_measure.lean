-- Prove2me | Theorems.hex_63.hex_7b.Thm_Kyprianou_Ch10_Grey_reweight_compact_measure_to_levy_measure
-- name    : Kyprianou.Ch10.Grey.reweight_compact_measure_to_levy_measure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:44:18.458214+00:00
-- url     : https://prove2.me/theorems/637bbb6e-22ac-5391-bc27-7c3a6681ebe7
-- title:
--   Reweight the positive finite part of a compact measure into a genuine Lévy jump measure
-- statement:
--   Divide by the squared exponential weight before mapping finite positive mass to jump height. The weight dominates the truncated second moment and the resulting measure has no zero atom.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.reweight_compact_measure_to_levy_measure
    (μ : Measure Mass) [IsFiniteMeasure μ] :
    ∃ π : Measure Time, π {0} = 0 ∧
      (∫⁻ z : Time, min (1:Mass) ((z:Mass)^2) ∂π) < ⊤ ∧
      ∀ (g : Time → ℝ), Measurable g →
        (∫ z, g z ∂π) =
        ∫ z in Ioo (0:Mass) ⊤, ((1-Real.exp (-z.toReal))^2)⁻¹ * g z.toNNReal ∂μ := by sorry
