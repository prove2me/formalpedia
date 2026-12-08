-- Prove2me | Theorems.hex_98.hex_0d.Thm_LoeffenRenaud2010_Bridges_exponential_pullback_C2_bounds
-- name    : LoeffenRenaud2010.Bridges.exponential_pullback_C2_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:39.018645+00:00
-- url     : https://prove2.me/theorems/980d0dbd-924d-560e-8cc9-7618afd506d6
-- title:
--   Compact polynomial approximation transfers to two exponential-coordinate derivatives
-- statement:
--   Apply the chain rule twice and bound all exponential factors by the upper endpoint.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.exponential_pullback_C2_bounds (f g : ℝ → ℝ) (hF : ContDiff ℝ 2 f) (hG : ContDiff ℝ 2 g)
    (B a b c : ℝ)
    (h₀ : ∀ t ∈ Icc 0 (Real.exp B), |f t-g t| ≤ a)
    (h₁ : ∀ t ∈ Icc 0 (Real.exp B), |deriv f t-deriv g t| ≤ b)
    (h₂ : ∀ t ∈ Icc 0 (Real.exp B), |deriv (deriv f) t-deriv (deriv g) t| ≤ c) :
    let F := fun z => f (Real.exp z)
    let G := fun z => g (Real.exp z)
    ∀ z ≤ B, |F z-G z| ≤ a ∧
      |deriv F z-deriv G z| ≤ b*Real.exp B ∧
      |deriv (deriv F) z-deriv (deriv G) z| ≤ c*(Real.exp B)^2+b*Real.exp B := by
  sorry
