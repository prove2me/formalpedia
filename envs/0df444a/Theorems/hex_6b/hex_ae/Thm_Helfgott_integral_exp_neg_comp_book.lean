-- Prove2me | Theorems.hex_6b.hex_ae.Thm_Helfgott_integral_exp_neg_comp_book
-- name    : Helfgott.integral_exp_neg_comp_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:25:19.843871+00:00
-- url     : https://prove2.me/theorems/6baed6ee-d2cd-5f35-b958-1b0dc7685acd
-- title:
--   Substitution u ↦ exp(−u) on the positive half-line
-- statement:
--   For any $g:\mathbb R\to\mathbb C$, $\int_{\mathbb R} e^{-u}\, g(e^{-u})\,du=\int_{0}^{\infty} g(v)\,dv$.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherel.integral_exp_neg_comp

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem integral_exp_neg_comp_book (g : ℝ → ℂ) :
    ∫ u : ℝ, Real.exp (-u) • g (Real.exp (-u)) = ∫ v in Set.Ioi (0 : ℝ), g v := by sorry

end Helfgott
