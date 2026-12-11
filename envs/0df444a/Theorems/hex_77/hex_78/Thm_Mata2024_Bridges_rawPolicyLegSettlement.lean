-- Prove2me | Theorems.hex_77.hex_78.Thm_Mata2024_Bridges_rawPolicyLegSettlement
-- name    : Mata2024.Bridges.rawPolicyLegSettlement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:00.790202+00:00
-- url     : https://prove2.me/theorems/7778d06d-44ab-594b-b855-cddd3c5bc597
-- title:
--   Raw Policy Leg Settlement
-- statement:
--   Raw Policy Leg Settlement. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawPolicyLegSettlement (x : ℝ) (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ)
    (hmL : Measurable L) (hmR : Measurable R) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable B ∧
      ∀ (T : ℝ≥0) (Y : ℝ≥0→ℝ), 0 < T →
        (∀ t, ContinuousWithinAt Y (Ici t) t) →
        ∀ (l r : ℝ≥0→ℝ), Monotone l → Monotone r → 0 ≤ l 0 → 0 ≤ r 0 →
          (∀ t, ContinuousWithinAt l (Ici t) t) →
          (∀ t, ContinuousWithinAt r (Ici t) t) →
          (∀ t < T,l t = L (t,Y) ∧ r t = R (t,Y)) →
          B (T,Y) = x+Y T-leftLim (fun a : ℝ => l a.toNNReal) (T:ℝ)+
            leftLim (fun a : ℝ => r a.toNNReal) (T:ℝ) := by sorry
