-- Prove2me | Theorems.hex_bc.hex_d7.Thm_AutobidInapprox_seq_revenue_benchmark_bounds
-- name    : AutobidInapprox.seq_revenue_benchmark_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:47.361788+00:00
-- url     : https://prove2.me/theorems/bcd72be7-75c5-59de-9992-2e745574263c
-- title:
--   The revenue benchmark of Theorem 4.5 is attained and lies between equilibrium revenue and OPT plus slack
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with at least one autobidder, nonnegative values and multiplier cap $M\ge1$. Fix a horizon $T\ge1$ and a slack $\beta\ge0$, and let
--
--   $$
--   \mathcal R=\Bigl\{\tfrac1T\textstyle\sum_{t=1}^T\mathrm{Rev}(m^{(t)},x^{(t)})\ :\ (m^{(t)},x^{(t)})_{t=1}^T\ \text{satisfies Definition 4.1 with slack }\beta\Bigr\},\qquad R^\ast=\sup\mathcal R,
--   $$
--
--   be the set of average revenues of second-price sequences satisfying the $\beta$-approximate time-average RoS constraints, and the revenue benchmark of Theorem 4.5. Then:
--
--   1. $R^\ast$ is attained, i.e. $R^\ast\in\mathcal R$;
--   2. every autobidding equilibrium $(m,x)$ has $\mathrm{Rev}(m,x)\le R^\ast$;
--   3. $R^\ast\le\mathrm{OPT}+|N|\beta$, where $\mathrm{OPT}$ is the optimal welfare of a feasible allocation.
--
--   So the revenue benchmark of Theorem 4.5 is a maximum, it dominates the revenue of every single-shot autobidding equilibrium, and it never exceeds the optimal welfare by more than the total RoS slack.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and Theorem 4.5 (pp. 18-20), objectives of Section 2 (p. 7)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Bounds on the revenue benchmark of Theorem 4.5** (Definition 4.1, Theorem 4.5 and the
objectives of Section 2, arXiv:2602.09110v1, pp. 7, 18-20). On an instance without reserve prices,
with at least one autobidder, nonnegative values and cap `M ≥ 1`, let `T ≥ 1`, `β ≥ 0`, and let
`R*` be the optimal average revenue over second-price sequences of length `T` satisfying the
`β`-approximate time-average RoS constraints. Then `R*` is attained, every autobidding equilibrium has
revenue at most `R*`, and `R* ≤ OPT + |N| β`, where `OPT` is the optimal welfare. -/
theorem seq_revenue_benchmark_bounds {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ)
    (hβ : 0 ≤ β) :
    let R := {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
    sSup R ∈ R ∧ (∀ m x, I.IsEquilibrium m x → I.revenue m x ≤ sSup R) ∧
      sSup R ≤ I.optAllocWelfare + Fintype.card N * β := by
  sorry

end AutobidInapprox
