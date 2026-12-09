-- Prove2me | Theorems.hex_6b.hex_f4.Thm_Renaud2019_Parisian_Bridges_noFlatOfGapVolterra
-- name    : Renaud2019.Parisian.Bridges.noFlatOfGapVolterra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:15.585929+00:00
-- url     : https://prove2.me/theorems/6bf4fa6e-c2df-56f2-88d6-3e80499b1921
-- title:
--   Nonzero jumps rule out a flat Volterra scale tail
-- statement:
--   At the first plateau, any negative jump of fixed size lands below the plateau for a nonempty interval, forcing strictly positive jump integrals, contrary to the renewal equation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false

/-- A nonzero negative jump measure prevents the increasing bounded-variation
scale from becoming constant. Just beyond the first candidate plateau, some
negative jumps land strictly below it, contradicting the Volterra equation. -/

theorem Renaud2019.Parisian.Bridges.noFlatOfGapVolterra (W : ℝ → ℝ) (ν : Measure ℝ) (d : ℝ)
    (hmon : Monotone W) (hC : ContinuousOn W (Ici 0))
    (hneg : ∀ x < 0, W x = 0) (hW0 : 0 < W 0)
    (hCut : ∀ x < 0, ν (Iio x) < ⊤)
    (hNonzero : ∃ ε > 0, 0 < ν (Iio (-ε)))
    (hJ : ∀ b > 0, IntervalIntegrable (fun x => ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂ν) volume 0 b)
    (hV : ∀ x ≥ 0, d*W x = 1+∫ u in (0 : ℝ)..x, ∫ y in Iio (0 : ℝ), W u-W (u+y) ∂ν) :
    ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by sorry
