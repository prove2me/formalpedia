-- Prove2me | Theorems.hex_a7.hex_82.Thm_AutobidInapprox_responsive_opt_of_msafe_nonpos
-- name    : AutobidInapprox.responsive_opt_of_msafe_nonpos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:45:24.462804+00:00
-- url     : https://prove2.me/theorems/a782304d-43de-52ee-ae01-3849c4c57da2
-- title:
--   Without pacing domination, responsive learning sequences attain the optimal welfare
-- statement:
--   Let $I$ be an instance of parallel second-price auctions with at least one autobidder, nonnegative values and multiplier cap $M\ge1$, and let $\mu\in\mathbb R$. Suppose that every autobidder $i$ has a nonpositive safe multiplier,
--
--   $$
--   m_{\mathrm{safe},i}=(1-\mu)\,\sup\{m_i\ge1:\ [1,m_i]\ \text{is pacing dominated for } i\}\ \le\ 0
--   $$
--
--   (Definitions 4.6 and 4.7; the supremum of the empty set is taken to be $0$, so this holds in particular when no interval $[1,m_i]$ is pacing dominated). Then for every horizon $T\ge1$ and all $\alpha,\beta\ge0$ there is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence of length $T$ whose average welfare equals the optimal welfare
--
--   $$
--   \mathrm{OPT}=\max_{x\ \text{feasible}}\sum_i\sum_j x_{ij}v_{ij}.
--   $$
--
--   Hence the hardness of approximating welfare over responsive learning sequences (Theorem 4.9) can only arise on instances where some autobidder has a positive safe multiplier: when pacing domination never occurs, Items 2 and 3 of Definition 4.7 impose no constraint beyond Definition 4.1, and uniform bidding with multiplier $1$ is already welfare-optimal.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definitions 4.6-4.7 (pp. 20-21), Theorem 4.9 (p. 21), remark before Theorem 1.8 (p. 6)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Without pacing-dominated intervals, responsive sequences reach the optimal welfare**
(Definitions 4.6-4.7 and Theorem 4.9, arXiv:2602.09110v1, pp. 20-21). On an instance with at least
one autobidder, nonnegative values and cap `M ≥ 1`, suppose every autobidder has safe multiplier
`m_{safe,i} ≤ 0` (for instance, when no interval `[1, m_i]` with `m_i ≥ 1` is pacing dominated).
Then for every `T ≥ 1`, `α, β ≥ 0` there is an `(α, β, μ)`-approximate responsive learning sequence
of length `T` whose average welfare equals the optimal welfare. -/
theorem responsive_opt_of_msafe_nonpos {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hms : ∀ i, I.msafe μ i ≤ 0) (T : ℕ) (hT : 1 ≤ T) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ m x, I.IsResponsive T α β μ m x ∧ I.seqWelfare T x = I.optAllocWelfare := by
  sorry

end AutobidInapprox
