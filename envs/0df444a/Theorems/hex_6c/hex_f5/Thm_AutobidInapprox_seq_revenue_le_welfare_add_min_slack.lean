-- Prove2me | Theorems.hex_6c.hex_f5.Thm_AutobidInapprox_seq_revenue_le_welfare_add_min_slack
-- name    : AutobidInapprox.seq_revenue_le_welfare_add_min_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:25:02.683397+00:00
-- url     : https://prove2.me/theorems/6cf5e0ea-9131-5856-a8a9-78f61bb0df7f
-- title:
--   Sequence revenue: $SeqRev\le SeqWel+\sum_i\min(\beta,(M-1)W_i)$
-- statement:
--   This bound on the revenue of second-price sequences (Definition 4.1) combines the additive and the multiplicative revenue bounds bidder by bidder.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints, with $p^{(t)}_{ij}=\max_{i'\ne i}m^{(t)}_{i'}v_{i'j}$ the second-price payment. For each autobidder $i$, let
--   $$W_i=\frac1T\sum_{t=1}^T\sum_{j}x^{(t)}_{ij}v_{ij}$$
--   be its time-average welfare. Then
--   $$\mathrm{SeqRev}\;\le\;\mathrm{SeqWel}+\sum_{i\in N}\min\bigl(\beta,\;(M-1)\,W_i\bigr).$$
--
--   Since $\min(\beta,(M-1)W_i)$ is at most $\beta$ and at most $(M-1)W_i$, this single inequality implies both $\mathrm{SeqRev}\le\mathrm{SeqWel}+|N|\beta$ and $\mathrm{SeqRev}\le M\cdot\mathrm{SeqWel}$. It is strictly stronger than either when some bidders have small welfare and others large welfare. Bidders that never win contribute nothing.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), revenue of a sequence (p. 19)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue of second-price sequences: combined additive and multiplicative bound**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1). For a second-price sequence satisfying the
`β`-approximate time-average RoS constraints on an instance with nonnegative values and cap `M`,
`SeqRev ≤ SeqWel + Σ_i min(β, (M - 1) W_i)`, where `W_i` is the time-average welfare of
autobidder `i`. This refines both `SeqRev ≤ SeqWel + |N| β` and `SeqRev ≤ M · SeqWel`. -/
theorem seq_revenue_le_welfare_add_min_slack {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (hseq : I.IsSecondPriceSeq T β m x) :
    I.seqRevenue T m x ≤ I.seqWelfare T x +
      ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  sorry

end AutobidInapprox
