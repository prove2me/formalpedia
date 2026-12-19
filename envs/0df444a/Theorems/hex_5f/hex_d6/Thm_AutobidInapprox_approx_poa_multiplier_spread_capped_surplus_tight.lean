-- Prove2me | Theorems.hex_5f.hex_d6.Thm_AutobidInapprox_approx_poa_multiplier_spread_capped_surplus_tight
-- name    : AutobidInapprox.approx_poa_multiplier_spread_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:13:43.928535+00:00
-- url     : https://prove2.me/theorems/5fd6fee0-4081-5ee6-9595-ae486954ce5d
-- title:
--   Tightness of the approximate spread bound $\kappa\,\mathrm{Wel}(y)+(\kappa-1+\beta)\mathrm{cs}\le(2\kappa-1+\beta)\mathrm{Wel}(x)+\beta(\kappa-1+\beta)\mathrm{nc}$
-- statement:
--   This result shows that the capped-surplus price-of-anarchy bound with multiplier spread $\kappa$ for $\beta$-approximate autobidding equilibria (Definition 2.5),
--
--   $$
--   \kappa\,\mathrm{Wel}(y)+(\kappa-1+\beta)\,\mathrm{cs}\le(2\kappa-1+\beta)\,\mathrm{Wel}(x)+\beta(\kappa-1+\beta)\,\mathrm{nc},
--   $$
--
--   is tight. Here $\mathrm{cs}$ is the surplus of the autobidders at the cap and $\mathrm{nc}$ is the total payment of the others, both at highest competing bids.
--
--   **Claim.** Let $M$ be a cap, let $\kappa\in[1,M]$, and let $\beta\in[0,1)$. There is a valid instance without reserve prices, with two autobidders and two items and cap $M$, together with a $\beta$-approximate autobidding equilibrium $(m,x)$ whose multipliers satisfy $m_i\le\kappa\,m_{i'}$, and an allocation $y$, such that:
--
--   1. $\mathrm{Wel}(x)=(1-\beta)\kappa$ and $\mathrm{Wel}(y)=(2-\beta)\kappa-(1-\beta)$;
--   2. the bound above holds with equality.
--
--   Equality holds in both regimes: when the winner is at the cap ($\kappa=M$, where $\mathrm{cs}=-\beta\kappa$ and $\mathrm{nc}=0$) and when it is not ($\kappa<M$, where $\mathrm{cs}=0$ and $\mathrm{nc}=\kappa$).
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus spread bound for approximate equilibria is tight** (Definition 2.5, p. 8,
and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M`, spread `κ ∈ [1, M]` and `β ∈ [0, 1)` there is a valid
no-reserve instance with two autobidders and two items, a `β`-approximate autobidding equilibrium `x`
with multiplier spread at most `κ` and an allocation `y` with `Wel(x) = (1 - β) κ` and
`Wel(y) = (2 - β) κ - (1 - β)`, such that
`κ · Wel(y) + (κ - 1 + β) · cs = (2κ - 1 + β) · Wel(x) + β (κ - 1 + β) · nc`
(`cs` = surplus of the capped autobidders, `nc` = payments of the others, at highest competing
bids). -/
theorem approx_poa_multiplier_spread_capped_surplus_tight (M κ β : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      IsAllocation y ∧ I.welfare x = (1 - β) * κ ∧ I.welfare y = (2 - β) * κ - (1 - β) ∧
      κ * I.welfare y + (κ - 1 + β) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) =
        (2 * κ - 1 + β) * I.welfare x + β * (κ - 1 + β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
