-- Prove2me | Theorems.hex_bd.hex_12.Thm_AutobidInapprox_cap_one_optimal
-- name    : AutobidInapprox.cap_one_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:11:49.042274+00:00
-- url     : https://prove2.me/theorems/bd12ade3-7807-591e-96c2-ed5a42ddf132
-- title:
--   With multiplier cap $M=1$ every autobidding equilibrium is welfare-optimal
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, no reserve prices, and multiplier cap $M=1$. Then every autobidding equilibrium $(m,x)$ (Definition 2.1) is welfare-optimal:
--
--   $$
--   \mathrm{Wel}(x)=\sup_{x^*}\mathrm{Wel}(x^*)=\sum_j\max_iv_{ij}.
--   $$
--
--   With $M=1$ every multiplier is forced to $m_i=1$, so the autobidders bid their values truthfully. In a second-price auction only top bidders win, so every item goes to autobidders that value it most. Every item is also fully allocated, since there are no reserves.
--
--   So the price of anarchy is $1$ when $M=1$. The welfare loss of autobidding equilibria, and with it the inapproximability results of Sections 3 and 4, needs multiplier caps $M>1$. This complements the existence of equilibria for $M=1$ (a special case of Proposition 2.4), where truthful bidding with top-value winners is shown to be an equilibrium.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), welfare benchmark of Section 2 (pp. 7-9), Proposition 2.4 (p. 8)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **With multiplier cap `M = 1` every equilibrium is welfare-optimal** (Definition 2.1 and the
benchmark of Section 2, arXiv:2602.09110v1, pp. 7-9; complements the special case `M = 1` of
Proposition 2.4). On an instance with nonnegative values, no reserve prices, at least one
autobidder and `M = 1`, every autobidding equilibrium `(m, x)` attains the optimal welfare:
`Wel(x) = sup_{x*} Wel(x*)`. The inefficiency of autobidding equilibria, and hence the hardness of
selecting a good one, requires multipliers above `1`. -/
theorem cap_one_optimal {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (hM : I.M = 1) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.welfare x = I.optAllocWelfare := by
  sorry

end AutobidInapprox
