-- Prove2me | Theorems.hex_cc.hex_ab.Thm_AutobidInapprox_approx_welfare_loss_le_revenue
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:00:07.627908+00:00
-- url     : https://prove2.me/theorems/ccab9ad4-0166-594b-9a6b-a23c16990d7f
-- title:
--   Welfare loss is at most revenue for $\beta$-approximate equilibria
-- statement:
--   Let $I$ be a valid instance (nonnegative values, $M\ge1$) without reserve prices, let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $\beta\le1$, and let $y$ be any allocation with every item fully allocated. Then
--
--   $$
--   \mathrm{Wel}(y)-\mathrm{Wel}(x)\;\le\;\mathrm{Rev}(m,x)
--   \qquad\text{and}\qquad
--   (1-\beta)\,\mathrm{Rev}(m,x)\;\le\;\mathrm{Wel}(x).
--   $$
--
--   So even for approximate equilibria, the welfare lost compared with any allocation is at most the revenue raised, and the revenue is at most $\mathrm{Wel}(x)/(1-\beta)$. This is the chain of inequalities in the proof of Proposition 2.6 (Section A.1) under the relaxed Definition 2.5. Combining the two inequalities yields the approximate price-of-anarchy bound $(1-\beta)\,\mathrm{Wel}(y)\le(2-\beta)\,\mathrm{Wel}(x)$.
--
--   The first inequality only uses that every item is fully allocated and that a winner's price is the highest competing bid, which is at least the value of the top-value bidder when that bidder does not win. It does not depend on $\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), proof of Proposition 2.6, Section A.1 (p. 26), applied to Definition 2.5 (p. 9)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss versus revenue for approximate equilibria** (the chain of inequalities in the
proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, applied to Definition 2.5).
Let `(m, x)` be a `β`-approximate autobidding equilibrium with `β ≤ 1` on a valid instance without
reserve prices, and let `y` be any allocation. Then `Wel(y) − Wel(x) ≤ Rev(m, x)` and
`(1 − β) · Rev(m, x) ≤ Wel(x)`. -/
theorem approx_welfare_loss_le_revenue {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β ≤ 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.welfare y - I.welfare x ≤ I.revenue m x ∧ (1 - β) * I.revenue m x ≤ I.welfare x := by
  sorry

end AutobidInapprox
