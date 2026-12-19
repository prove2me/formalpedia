-- Prove2me | Theorems.hex_ae.hex_85.Thm_AutobidInapprox_sbe_approx_revenue
-- name    : AutobidInapprox.sbe_approx_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:18:47.023912+00:00
-- url     : https://prove2.me/theorems/ae85810b-f26a-5e8c-9527-2ea837615d57
-- title:
--   Revenue of approximate equilibria of the price-of-anarchy instance lies in $[1,(1+\varepsilon)/(1-\beta)]$
-- statement:
--   Fix $0<\varepsilon\le1$ and consider the price-of-anarchy instance with two autobidders and two items, values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. Let $0\le\beta<1/2$ satisfy $1+\beta\le(1+\varepsilon)(1-\beta)^2$.
--
--   1. Every $\beta$-approximate autobidding equilibrium $(m,x)$ (Definition 2.5) has revenue equal to autobidder $1$'s multiplier, and
--   $$
--   1\le\mathrm{Rev}(m,x)=m_1\le\frac{1+\varepsilon}{1-\beta}.
--   $$
--   2. The lower bound is attained: the multipliers $m=(2/\varepsilon,\,1)$, with both items allocated to autobidder $0$, form a $\beta$-approximate equilibrium of revenue $1$.
--
--   Every approximate equilibrium of this instance allocates both items to autobidder $0$, who pays nothing for item $0$ and pays autobidder $1$'s bid $m_1$ for item $1$. The bounds follow from $m_1\ge1$ and from autobidder $0$'s approximate RoS constraint. The result complements the welfare statement for the same instance: equilibrium revenue on this instance can be as low as $1$, while the optimal welfare is $2$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue of approximate equilibria of the price-of-anarchy instance**
(Definition 2.5 and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` consider two
autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε` and no reserve prices,
and let `0 ≤ β < 1/2` with `1 + β ≤ (1 + ε)(1 − β)²`. Every `β`-approximate autobidding equilibrium
`(m, x)` has revenue equal to autobidder `1`'s multiplier, and
`1 ≤ Rev(m, x) ≤ (1 + ε)/(1 − β)`. The lower bound is attained by the multipliers `(2/ε, 1)` with
both items allocated to autobidder `0`. -/
theorem sbe_approx_revenue (ε β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (hβε : 1 + β ≤ (1 + ε) * (1 - β) ^ 2) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    (∀ m x, I.IsApproxEquilibrium β m x →
      I.revenue m x = m 1 ∧ 1 ≤ I.revenue m x ∧ I.revenue m x ≤ (1 + ε) / (1 - β)) ∧
    (I.IsApproxEquilibrium β ![2 / ε, 1] (fun i _ => if i = 0 then 1 else 0) ∧
      I.revenue ![2 / ε, 1] (fun i _ => if i = 0 then 1 else 0) = 1) := by
  sorry

end AutobidInapprox
