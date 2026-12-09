-- Prove2me | Theorems.hex_51.hex_e6.Thm_Renaud2019_Parisian_Bridges_geometricRecordIntegralSandwich
-- name    : Renaud2019.Parisian.Bridges.geometricRecordIntegralSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:23.905897+00:00
-- url     : https://prove2.me/theorems/51e60224-5e44-5226-8b31-bebce512e65e
-- title:
--   Sandwich an antitone record integral by two geometric sums
-- statement:
--   Partition the positive axis into uniform half-open cells and sum the extrema in each cell.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

open MeasureTheory Set Function Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An antitone payoff in record level has its integral bounded by two
geometric sums whenever its values on the uniform level grid do. -/

theorem Renaud2019.Parisian.Bridges.geometricRecordIntegralSandwich (F : ℝ → ℝ≥0∞) (hf : AntitoneOn F (Ici 0))
    (h l r : ℝ) (hh : 0 < h) (hl : 0 ≤ l) (hl1 : l < 1)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hlo : ∀ n : ℕ, ENNReal.ofReal (l^(n+1)) ≤ F ((n+1 : ℝ)*h))
    (hhi : ∀ n : ℕ, F ((n : ℝ)*h) ≤ ENNReal.ofReal (r^n)) :
    ENNReal.ofReal (h*l/(1-l)) ≤ (∫⁻ y in Ioi (0 : ℝ), F y) ∧
      (∫⁻ y in Ioi (0 : ℝ), F y) ≤ ENNReal.ofReal (h/(1-r)) := by sorry
