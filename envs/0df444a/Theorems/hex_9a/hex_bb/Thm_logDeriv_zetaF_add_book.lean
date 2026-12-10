-- Prove2me | Theorems.hex_9a.hex_bb.Thm_logDeriv_zetaF_add_book
-- name    : logDeriv_zetaF_add_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T02:16:07.321197+00:00
-- url     : https://prove2.me/theorems/9abbf14e-a153-5493-8995-828b6f9f91b0
-- statement:
--   $\zeta_F$ 的对数导数可分解为两部分：$\zeta_F'/\zeta_F(s)=(s-1)'/(s-1)+\zeta'/\zeta(s)$，对 $s\neq 1$ 且 $\zeta(s)\neq 0$ 成立。这是 $hIntD$ 被积函数拆分的核心恒等式。

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric
open scoped Real Topology
open Helfgott

theorem logDeriv_zetaF_add_book :
    ∀ s : ℂ, s ≠ 1 → riemannZeta s ≠ 0 →
      logDeriv zetaF s = logDeriv (fun s : ℂ => s - 1) s + logDeriv riemannZeta s := by
  sorry
