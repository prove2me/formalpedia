-- Prove2me | Theorems.hex_92.hex_13.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedGradient
-- name    : Renaud2019.Parisian.Bridges.initialDividendFundedGradient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:53:05.072633+00:00
-- url     : https://prove2.me/theorems/92131e9e-1ecc-520e-81c0-b67d03eb467c
-- title:
--   Gradient pays for the initial dividend atom
-- statement:
--   Apply the derivative bound on the segment from original reserve to funded post-payment reserve.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.initialDividendFundedGradient (f : ℝ → ℝ) (x d R α : ℝ) (hf : Differentiable ℝ f)
    (hx : x ≤ R) (hd : 0 ≤ d) (hFund : d ≤ max 0 x)
    (hGrad : ∀ y ∈ Icc (0:ℝ) R, α ≤ deriv f y) :
    f (x-d)+α*d ≤ f x := by sorry
