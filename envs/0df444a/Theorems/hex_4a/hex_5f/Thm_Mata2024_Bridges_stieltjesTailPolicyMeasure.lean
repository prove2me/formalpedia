-- Prove2me | Theorems.hex_4a.hex_5f.Thm_Mata2024_Bridges_stieltjesTailPolicyMeasure
-- name    : Mata2024.Bridges.stieltjesTailPolicyMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:26.104233+00:00
-- url     : https://prove2.me/theorems/4a5f8b5a-934b-598b-abba-5bb3b2978e2f
-- title:
--   Stieltjes Tail Policy Measure
-- statement:
--   Stieltjes Tail Policy Measure. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.stieltjesTailPolicyMeasure (A : ℝ≥0→ℝ) (hA : Monotone A) (ha : 0 ≤ A 0)
    (hc : ∀ t, ContinuousWithinAt A (Ici t) t) (T : ℝ≥0) (hT : 0 < T) :
    let l := leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)
    let B (s : ℝ≥0) := A (T+s)-l
    Monotone B ∧ 0 ≤ B 0 ∧ (∀ t, ContinuousWithinAt B (Ici t) t) ∧
      (pathMeasure A).restrict (Ici (T:ℝ)) = (pathMeasure B).map (fun s => (T:ℝ)+s) := by sorry
