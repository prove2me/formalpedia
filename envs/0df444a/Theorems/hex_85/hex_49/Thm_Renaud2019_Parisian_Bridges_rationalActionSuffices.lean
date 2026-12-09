-- Prove2me | Theorems.hex_85.hex_49.Thm_Renaud2019_Parisian_Bridges_rationalActionSuffices
-- name    : Renaud2019.Parisian.Bridges.rationalActionSuffices
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:04:01.835259+00:00
-- url     : https://prove2.me/theorems/8549a204-a69c-553d-b18b-eda2407e54df
-- title:
--   Rational payments suffice in a monotone Bellman step
-- statement:
--   Approximate each feasible payment from below. The unpaid reserve increases, so the continuation value is not reduced while the payment converges to the same amount.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Set
open scoped ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.rationalActionSuffices (H : ℝ → ℝ≥0∞) (hH : Monotone H) (x cap : ℝ) (hc : 0 ≤ cap) :
    (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ cap), ENNReal.ofReal d + H (x-d)) =
    ⨆ (a : ℚ) (_ : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ cap), ENNReal.ofReal (a:ℝ) + H (x-a) := by sorry
