-- Prove2me | Theorems.hex_54.hex_f0.Thm_Noba2021_Bridges_twoCashLimitsOfVariationLower
-- name    : Noba2021.Bridges.twoCashLimitsOfVariationLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:40:13.983999+00:00
-- url     : https://prove2.me/theorems/54f08b00-5b7a-563b-9799-f74741b1c50b
-- title:
--   Lower semicontinuity of variation controls both cash limits
-- statement:
--   Componentwise bounds and variation convergence force each regulator’s cumulative cash to converge.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.twoCashLimitsOfVariationLower (Y : ℝ → ℝ) (Yn : ℕ → ℝ → ℝ) (S : Set ℝ)
    (L R : ℕ → ℝ) (l r : ℝ)
    (hY : ∀ t ∈ S, Tendsto (fun n => Yn n t) atTop (𝓝 (Y t)))
    (h0 : eVariationOn Y S = ENNReal.ofReal (l+r))
    (hV : ∀ n, eVariationOn (Yn n) S ≤ ENNReal.ofReal (L n+R n))
    (hL : ∀ n, 0 ≤ L n ∧ L n ≤ l) (hR : ∀ n, 0 ≤ R n ∧ R n ≤ r) :
    Tendsto L atTop (𝓝 l) ∧ Tendsto R atTop (𝓝 r) := by sorry
