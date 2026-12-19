-- Prove2me | Theorems.hex_5b.hex_f1.Thm_AutobidInapprox_seq_welfare_limit_range
-- name    : AutobidInapprox.seq_welfare_limit_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:37:41.470672+00:00
-- url     : https://prove2.me/theorems/5bf183a6-5267-5bbd-9854-aada10213318
-- title:
--   Long-horizon welfare of second-price sequences: limits, price of anarchy 2, and equilibrium range
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with at least one autobidder, nonnegative values and multiplier cap $M\ge1$, and fix a slack $\beta\ge0$. For $T\ge1$ let
--
--   $$
--   \mathrm{MIN}_T=\inf\ \overline{\mathrm{Wel}}_T,\qquad \mathrm{OPT}_T=\sup\ \overline{\mathrm{Wel}}_T,
--   $$
--
--   where $\overline{\mathrm{Wel}}_T=\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})$ ranges over all second-price sequences of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then there are real numbers $L_{\min}\le L_{\max}$ with
--
--   $$
--   \mathrm{MIN}_T\to L_{\min},\qquad \mathrm{OPT}_T\to L_{\max}\qquad (T\to\infty),
--   $$
--
--   such that
--
--   1. $\mathrm{OPT}\le 2L_{\min}+|N|\beta$, where $\mathrm{OPT}$ is the maximum welfare of a feasible allocation (the long-horizon price of anarchy is at most $2$, up to the additive slack $|N|\beta$);
--   2. every autobidding equilibrium $(m,x)$ satisfies $L_{\min}\le\mathrm{Wel}(x)\le L_{\max}$.
--
--   The statement collects the long-horizon behaviour of the welfare objective used in Section 4 (Theorem 4.9): the worst-case and best-case welfare of second-price sequences stabilise as the horizon grows, the limiting worst case still enjoys the price-of-anarchy guarantee of Proposition 2.6, and the limiting interval contains the welfare of every single-shot autobidding equilibrium.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and welfare objective of Section 4 (pp. 18-20), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox

/-- **Range of the long-horizon welfare of second-price sequences** (Definition 4.1, the welfare
objective of Section 4 and Proposition 2.6, arXiv:2602.09110v1, pp. 7, 18-20). On an instance without
reserve prices, with at least one autobidder, nonnegative values and cap `M ≥ 1`, fix `β ≥ 0`. The
worst (`MIN_T`) and best (`OPT_T`) average welfare of length-`T` second-price sequences satisfying
the `β`-approximate time-average RoS constraints converge to limits `Lmin ≤ Lmax`, and
`OPT ≤ 2 Lmin + |N| β`, while every autobidding equilibrium has welfare in `[Lmin, Lmax]`. -/
theorem seq_welfare_limit_range {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ Lmin Lmax : ℝ,
      Tendsto (fun T : ℕ => sInf {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 Lmin) ∧
      Tendsto (fun T : ℕ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 Lmax) ∧
      Lmin ≤ Lmax ∧ I.optAllocWelfare ≤ 2 * Lmin + Fintype.card N * β ∧
      ∀ m x, I.IsEquilibrium m x → Lmin ≤ I.welfare x ∧ I.welfare x ≤ Lmax := by
  sorry

end AutobidInapprox
