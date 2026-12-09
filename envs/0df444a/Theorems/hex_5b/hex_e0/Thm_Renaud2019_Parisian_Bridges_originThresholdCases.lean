-- Prove2me | Theorems.hex_5b.hex_e0.Thm_Renaud2019_Parisian_Bridges_originThresholdCases
-- name    : Renaud2019.Parisian.Bridges.originThresholdCases
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:46:45.486799+00:00
-- url     : https://prove2.me/theorems/5be028aa-aa45-5373-a1b3-ff594d7b079e
-- title:
--   Algebra of the three Parisian barrier origin regimes
-- statement:
--   Insert the exact scale-origin values and right derivatives for Gaussian, infinite-activity and finite-activity models, and clear the positive factors.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Data.EReal.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.originThresholdCases (θ p q σ d w : ℝ) (m : ℝ≥0∞) (r : EReal)
    (hp : 0 < p) (hσ0 : 0 ≤ σ)
    (hGauss : 0 < σ → w = 0 ∧ r = ((2/σ^2 : ℝ) : EReal))
    (hInfinite : σ = 0 → m = ⊤ → r = ⊤)
    (hFinite : σ = 0 → m < ⊤ →
      0 < d ∧ w = 1/d ∧ r = (((q+m.toReal)/d^2 : ℝ) : EReal)) :
    (((θ*(θ-p*w)/p : ℝ) : EReal) < r) ↔
      (0 < σ ∧ θ^2/p < 2/σ^2) ∨ (σ = 0 ∧ m = ⊤) ∨
      (σ = 0 ∧ m < ⊤ ∧ d*θ/p*(θ-p/d) < (q+m.toReal)/d) := by sorry
