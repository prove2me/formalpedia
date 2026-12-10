-- Prove2me | Theorems.hex_7e.hex_0e.Thm_zetaF_Bz_facts_book
-- name    : zetaF_Bz_facts_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T01:13:20.272148+00:00
-- url     : https://prove2.me/theorems/7e0e4b3e-5057-5da0-8d7d-bbebb3c205f5
-- statement:
--   $B_\zeta$ 的四条初等性质：$B_\zeta(T)\ge 1$；$B_\zeta$ 随 $|T|$ 单调；$\log(B_\zeta(T)/0.355)\le 39+2.6|T|$；以及 $|\zeta_F(2+iT)|<B_\zeta(T)$。

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric Set Filter
open scoped Real Topology
open Helfgott

theorem zetaF_Bz_facts_book :
    (∀ T : ℝ, 1 ≤ Bz T) ∧
      (∀ T T' : ℝ, |T| ≤ |T'| → Bz T ≤ Bz T') ∧
      (∀ T : ℝ, Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * |T|) ∧
      (∀ T : ℝ, ‖zetaF (2 + T * I)‖ < Bz T) := by
  sorry
