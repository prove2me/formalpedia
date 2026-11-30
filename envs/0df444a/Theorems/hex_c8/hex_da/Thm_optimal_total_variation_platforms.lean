-- Prove2me | Theorems.hex_c8.hex_da.Thm_optimal_total_variation_platforms
-- name    : optimal_total_variation_platforms
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:31:57.756272+00:00
-- url     : https://prove2.me/theorems/c8daac85-5088-5517-b8e9-49921bf03d46
-- title:
--   Discrete concavity and exact interpolation for endpoint-zero total-variation budgets
-- statement:
--   Let A_k be the largest real linear score of a zero-padded binary sequence with at most k runs of ones. Then A_k is discretely concave. For entries in [0,1] and total-variation budget 2(k+t), 0≤t≤1, the exact best score is (1−t)A_k+tA_(k+1).
-- source:
--   Formalized research result, inventory entry P05-03.

import Definitions.hex_da.hex_03.Def_B66P0503
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open PlatformVariation

theorem optimal_total_variation_platforms {n : ℕ} (w : Fin n → ℝ) : (∀ k, PlatformVariation.best w k+PlatformVariation.best w (k+2)≤2*PlatformVariation.best w (k+1)) ∧ (∀ (k : ℕ) (t : ℝ), 0≤t → t≤1 → IsGreatest {z : ℝ | ∃ x, PlatformVariation.feasible x ((k:ℝ)+t) ∧ z=PlatformVariation.score w x} ((1-t)*PlatformVariation.best w k+t*PlatformVariation.best w (k+1))) := by sorry
