-- Prove2me | Theorems.hex_bc.hex_48.Thm_zetaF_right_bound_book
-- name    : zetaF_right_bound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T00:53:20.2635+00:00
-- url     : https://prove2.me/theorems/bc4827c0-3e2e-5dd7-9376-6a7d67bd74c4
-- statement:
--   右半平面竖线上的对数导数界：对任意 $y$，$\zeta'/\zeta(3/2+iy)$ 的模不超过 $\sum\Lambda(n)n^{-3/2}$，且 $\zeta_F'/\zeta_F(3/2+iy)$ 的模不超过同一个和加 $2$。

import Mathlib
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex Metric ArithmeticFunction
open scoped Real Topology
open Helfgott

theorem zetaF_right_bound_book :
    ∀ y : ℝ, ‖logDeriv riemannZeta (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ‖logDeriv zetaF (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) + 2 := by
  sorry
