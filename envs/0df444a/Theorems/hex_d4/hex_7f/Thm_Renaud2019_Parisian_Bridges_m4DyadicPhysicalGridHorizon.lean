-- Prove2me | Theorems.hex_d4.hex_7f.Thm_Renaud2019_Parisian_Bridges_m4DyadicPhysicalGridHorizon
-- name    : Renaud2019.Parisian.Bridges.m4DyadicPhysicalGridHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:13.370027+00:00
-- url     : https://prove2.me/theorems/d47f1a38-b884-5fa9-ab60-78bd7b9f6e5d
-- title:
--   Dyadic physical grid horizon
-- statement:
--   Truncating the dyadic grid at (n+1) physical time units still eventually contains every bounded relative payout time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

open Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Truncating the dyadic grid at (n+1) physical time units still
eventually contains every bounded relative payout time. -/

theorem Renaud2019.Parisian.Bridges.m4DyadicPhysicalGridHorizon (b : ℝ≥0∞) (hb : b < ⊤) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (((k:ℝ≥0)/(2:ℝ≥0)^n:ℝ≥0):ℝ≥0∞) < b →
      k < (n+1)*(2:ℕ)^n := by sorry
