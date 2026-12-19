-- Prove2me | Theorems.hex_77.hex_85.Thm_AutobidInapprox_approx_equilibrium_revenue_near
-- name    : AutobidInapprox.approx_equilibrium_revenue_near
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:09:24.808627+00:00
-- url     : https://prove2.me/theorems/778595d0-fa1e-5283-802f-a545dfbc332b
-- title:
--   Small-$\beta$ approximate equilibria have nearly exact-equilibrium revenue
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Write $\mathrm{Rev}(m,x)=\sum_{i,j}x_{ij}p_{ij}(m)$ for the revenue, where $p_{ij}(m)$ is the price paid per unit of item $j$ by autobidder $i$ (the highest competing bid, here). For every $\varepsilon>0$ there is $\delta>0$ with the following property. If $0\le\beta\le\delta$ and $(m,x)$ is a $\beta$-approximate autobidding equilibrium (Definition 2.5), then some exact autobidding equilibrium $(m',x')$ (Definition 2.1) satisfies
--
--   $$
--   \big|\mathrm{Rev}(m,x)-\mathrm{Rev}(m',x')\big|\le\varepsilon .
--   $$
--
--   Hence, for sufficiently small $\beta$, the revenue of every $\beta$-approximate equilibrium lies within $\varepsilon$ of the range of revenues of exact equilibria. This is the revenue counterpart of the corresponding welfare statement.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 2.5 (p. 9), revenue (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
/-- **The revenue of a small-`β` approximate equilibrium is nearly that of an exact equilibrium**
(Definitions 2.1 and 2.5, arXiv:2602.09110v1, pp. 7-9). On an instance without reserve prices, with
at least one autobidder, nonnegative values and cap `M ≥ 1`: for every `ε > 0` there is `δ > 0` such
that for every `β`-approximate autobidding equilibrium `(m, x)` with `0 ≤ β ≤ δ` some exact autobidding
equilibrium `(m', x')` has `|Rev(m, x) − Rev(m', x')| ≤ ε`. -/
theorem approx_equilibrium_revenue_near {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ δ → ∀ m x, I.IsApproxEquilibrium β m x →
      ∃ m' x', I.IsEquilibrium m' x' ∧ |I.revenue m x - I.revenue m' x'| ≤ ε := by
  sorry

end AutobidInapprox
