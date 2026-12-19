-- Prove2me | Theorems.hex_5e.hex_1b.Thm_AutobidInapprox_seq_slack_mono
-- name    : AutobidInapprox.seq_slack_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:33.528483+00:00
-- url     : https://prove2.me/theorems/5e1bd7ff-9ac5-5632-87e1-7a032fbb2293
-- title:
--   Second-price sequences are monotone in the RoS slack $\beta$
-- statement:
--   Let $I$ be an instance of parallel second-price auctions and $T\in\mathbb N$. If a sequence $(m^{(t)},x^{(t)})_{t=1}^{T}$ is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), and $\beta'\ge\beta$, then it also satisfies the $\beta'$-approximate time-average RoS constraints, because for every autobidder $i$
--
--   $$
--   \frac1T\sum_{t}\sum_jx^{(t)}_{ij}v_{ij}\;\ge\;\frac1T\sum_t\sum_jx^{(t)}_{ij}p^{(t)}_j-\beta\;\ge\;\frac1T\sum_t\sum_jx^{(t)}_{ij}p^{(t)}_j-\beta'.
--   $$
--
--   Consequently, the set of average revenues and the set of average welfares achieved by such length-$T$ sequences grow with the slack: every value achievable with slack $\beta$ is achievable with slack $\beta'$. In particular, the optimal average revenue and welfare are nondecreasing in $\beta$, which is the monotonicity underlying the "sufficiently small $\beta$" in Theorems 4.5 and 4.9.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), Item 4

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Sequences are monotone in the slack** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19). A
second-price sequence satisfying the `β`-approximate time-average RoS constraints satisfies the
`β'`-approximate ones for every `β' ≥ β`. Consequently, for `T ≥ 1` the optimal average revenue and
the optimal average welfare over such sequences of length `T` are nondecreasing in the slack: every
value achieved with slack `β` is achieved with slack `β'`. -/
theorem seq_slack_mono {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (β β' : ℝ) (hβ : β ≤ β') (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsSecondPriceSeq T β m x) :
    I.IsSecondPriceSeq T β' m x ∧
      {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ⊆
        {r | ∃ m x, I.IsSecondPriceSeq T β' m x ∧ r = I.seqRevenue T m x} ∧
      {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} ⊆
        {w | ∃ m x, I.IsSecondPriceSeq T β' m x ∧ w = I.seqWelfare T x} := by
  sorry

end AutobidInapprox
