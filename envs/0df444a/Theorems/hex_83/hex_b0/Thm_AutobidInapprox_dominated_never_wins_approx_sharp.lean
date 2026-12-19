-- Prove2me | Theorems.hex_83.hex_b0.Thm_AutobidInapprox_dominated_never_wins_approx_sharp
-- name    : AutobidInapprox.dominated_never_wins_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:06:17.953098+00:00
-- url     : https://prove2.me/theorems/83b0e500-8e4b-58cf-88be-a4b5df1e41de
-- title:
--   Domination rule is sharp at $Mv_{ij}=(1-\beta)v_{i'j}$
-- statement:
--   This shows that the [domination rule for approximate equilibria](p2m:theorem/fb8d9a2e-36e4-5ecb-834b-ff06c19f53e3) needs a strict inequality. That rule says: if $Mv_{ij}<(1-\beta)v_{i'j}$ and $v_{ij}\ge0$, then $x_{ij}=0$ in every $\beta$-approximate autobidding equilibrium (Definition 2.5, Item 1; Remark 2.7). The rule is what lets the gadget analysis ignore autobidders whose highest possible bid is far below a competitor's lowest possible bid.
--
--   Fix $0\le\beta<1$ and $M\ge1$. Consider the instance with two autobidders and two items, maximum multiplier $M$, no reserve prices, and values
--
--   $$
--   v_{0}=(1,\ M),\qquad v_{1}=\Big(\frac{M}{1-\beta},\ 0\Big).
--   $$
--
--   Here $v_{00}=1>0$ and $Mv_{00}=(1-\beta)v_{10}$, so the domination rule holds with equality. Then there is a $\beta$-approximate autobidding equilibrium $(m,x)$ of this instance in which autobidder $0$ wins all of item $0$:
--
--   $$
--   x_{00}=1.
--   $$
--
--   Autobidder $0$ bids $M$ at the maximal multiplier, which exactly matches $(1-\beta)$ times the competitor's lowest bid $M/(1-\beta)$. It covers its overpayment on item $0$ with the surplus on item $1$, which only it values.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 2.5 Item 1 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Sharpness of the domination rule under approximate equilibria** (arXiv:2602.09110v1,
Definition 2.5, Item 1, p. 9, and Remark 2.7). The rule `dominated_never_wins_approx` (if
`M v_{ij} < (1 − β) v_{i'j}` then `x_{ij} = 0`) needs the strict inequality: for every
`0 ≤ β < 1` and `M ≥ 1` there is an instance with two autobidders and two items, with
`M v_{00} = (1 − β) v_{10}` and `v_{00} > 0`, and a `β`-approximate autobidding equilibrium in which
autobidder `0` wins all of item `0`. -/
theorem dominated_never_wins_approx_sharp (β M : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ 0 < I.val 0 0 ∧ I.M * I.val 0 0 = (1 - β) * I.val 1 0 ∧
      I.IsApproxEquilibrium β m x ∧ x 0 0 = 1 := by
  sorry

end AutobidInapprox
