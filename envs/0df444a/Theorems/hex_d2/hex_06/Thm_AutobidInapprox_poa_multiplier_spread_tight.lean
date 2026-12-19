-- Prove2me | Theorems.hex_d2.hex_06.Thm_AutobidInapprox_poa_multiplier_spread_tight
-- name    : AutobidInapprox.poa_multiplier_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:40:42.935363+00:00
-- url     : https://prove2.me/theorems/d206d4d3-3657-5f18-a557-386d5c0ed880
-- title:
--   The spread bound $2-1/\kappa$ is tight for every cap $M\ge\kappa$
-- statement:
--   For all real numbers $1\le\kappa\le M$, there is an instance with two autobidders, two items, nonnegative values, no reserve prices, and multiplier cap $M$, together with an autobidding equilibrium $(m,x)$ (Definition 2.1), such that:
--
--   1. the multipliers have spread at most $\kappa$, that is, $m_i\le\kappa\,m_{i'}$ for all $i,i'$;
--   2. the equilibrium welfare is $\mathrm{Wel}(x)=1$;
--   3. the optimal welfare is
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)=2-\frac1\kappa .
--   $$
--
--   The instance has values $v_{1}=(1/\kappa,\;1-1/\kappa)$ and $v_{2}=(1,\;0)$ and multipliers $m=(\kappa,1)$. Autobidder 1 wins both items, and its return-on-spend constraint binds.
--
--   Every equilibrium with multiplier spread at most $\kappa$ satisfies $\kappa\,\mathrm{OPT}\le(2\kappa-1)\mathrm{Wel}$. This example shows that bound is attained, so the worst-case price of anarchy over equilibria with spread at most $\kappa$ is exactly $2-1/\kappa$, independently of the cap $M\ge\kappa$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), price of anarchy (2) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The spread bound `2 − 1/κ` on the price of anarchy is tight for every spread and cap**
(Definition 2.1 and the price of anarchy (2), arXiv:2602.09110v1, pp. 8-9; cf. Proposition 2.6). For
all `1 ≤ κ ≤ M` there is a plain instance with two autobidders, two items, nonnegative values and
multiplier cap `M`, having an autobidding equilibrium whose multipliers have spread at most `κ`,
welfare `1`, and optimal welfare `2 − 1/κ`. Together with `poa_multiplier_spread` this shows that
the worst-case price of anarchy over equilibria with multiplier spread at most `κ` is exactly
`2 − 1/κ`, whatever the cap `M ≥ κ`. -/
theorem poa_multiplier_spread_tight (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      I.welfare x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ := by
  sorry

end AutobidInapprox
