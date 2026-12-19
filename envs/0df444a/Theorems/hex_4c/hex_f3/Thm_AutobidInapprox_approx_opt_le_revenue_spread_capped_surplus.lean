-- Prove2me | Theorems.hex_4c.hex_f3.Thm_AutobidInapprox_approx_opt_le_revenue_spread_capped_surplus
-- name    : AutobidInapprox.approx_opt_le_revenue_spread_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:05:54.446692+00:00
-- url     : https://prove2.me/theorems/4cf3b1dd-b408-5eaa-bc9c-eee50aab8882
-- title:
--   Spread $\kappa$, approximate: $\kappa\,\mathrm{Wel}(y)\le(2\kappa-1+\beta)\mathrm{Rev}+\kappa\,\mathrm{cs}+\beta(3\kappa-2+2\beta)\mathrm{nc}$
-- statement:
--   This result is the approximate-equilibrium revenue guarantee with parameter $\kappa$, refined by the surplus of the autobidders at the cap.
--
--   **Setting.** Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $0\le\beta\le1$ on a valid instance without reserve prices whose multipliers satisfy $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$, and let $y$ be any allocation. Write $h_{ij}$ for the highest competing bid, and define:
--
--   1. the capped surplus $\displaystyle\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$;
--   2. the uncapped payments $\displaystyle\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$.
--
--   **Claim.**
--
--   $$
--   \kappa\,\mathrm{Wel}(y)\le(2\kappa-1+\beta)\,\mathrm{Rev}(m,x)+\kappa\,\mathrm{cs}+\beta(3\kappa-2+2\beta)\,\mathrm{nc}.
--   $$
--
--   At $\beta=0$ it is the exact bound $\kappa\,\mathrm{OPT}\le(2\kappa-1)\,\mathrm{Rev}+\kappa\,\mathrm{cs}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus for approximate equilibria, multiplier spread version**
(Definition 2.5, p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1,
p. 26, of arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`0 ≤ β ≤ 1` on a valid instance without reserve prices whose multipliers satisfy `m_i ≤ κ m_{i'}` for all `i, i'`, and let `y` be any allocation. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` and `nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}`
(`h` = highest competing bid),
`κ · Wel(y) ≤ (2κ - 1 + β) · Rev(m, x) + κ · cs + β (3κ - 2 + 2β) · nc`. -/
theorem approx_opt_le_revenue_spread_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.welfare y ≤
      (2 * κ - 1 + β) * I.revenue m x +
        κ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) +
        β * (3 * κ - 2 + 2 * β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
