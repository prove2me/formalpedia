-- Prove2me | Theorems.hex_52.hex_27.Thm_Mata2024_Bridges_stieltjesDiscountedTailSplit
-- name    : Mata2024.Bridges.stieltjesDiscountedTailSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:55.38827+00:00
-- url     : https://prove2.me/theorems/52274375-7c9e-5a3a-8c63-72604bdd403b
-- title:
--   Stieltjes Discounted Tail Split
-- statement:
--   Stieltjes Discounted Tail Split. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stieltjesDiscountedTailSplit (A : ℝ≥0→ℝ) (hA : Monotone A) (ha : 0 ≤ A 0)
    (hc : ∀ t, ContinuousWithinAt A (Ici t) t) (T : ℝ≥0) (hT : 0 < T)
    (D K : ℝ→ℝ≥0∞) (hD : Measurable D) (hK : Measurable K)
    (h : ∀ s ≥ 0, D ((T:ℝ)+s) = D T*K s) :
    let l := leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)
    let B (s : ℝ≥0) := A (T+s)-l
    (∫⁻ s,D s ∂pathMeasure A) =
      (∫⁻ s in Ico (0:ℝ) (T:ℝ),D s ∂pathMeasure A) +
        D T*(∫⁻ s,K s ∂pathMeasure B) := by sorry
