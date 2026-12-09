-- Prove2me | Theorems.hex_da.hex_32.Thm_Helfgott_integral_exp_neg_comp_real_book
-- name    : Helfgott.integral_exp_neg_comp_real_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:11:47.85828+00:00
-- url     : https://prove2.me/theorems/da321e67-8d54-5926-9f03-30f79ae54495
-- title:
--   Substitution $u\mapsto e^{-u}$ for real-valued integrands
-- statement:
--   For any real-valued $g$, $\int_{\mathbb R}e^{-u}g(e^{-u})\,du=\int_0^\infty g(v)\,dv$. The real companion of the complex-valued substitution formula, used to convert logarithmic moments of $\Phi$ into moments of the smoothing on $(0,\infty)$.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherel.integral_exp_neg_comp (real case)

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem integral_exp_neg_comp_real_book (g : ℝ → ℝ) :
    ∫ u : ℝ, Real.exp (-u) * g (Real.exp (-u)) = ∫ v in Set.Ioi (0 : ℝ), g v := by sorry

end Helfgott
