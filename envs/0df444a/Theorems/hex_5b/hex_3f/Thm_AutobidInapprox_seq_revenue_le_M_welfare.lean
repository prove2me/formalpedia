-- Prove2me | Theorems.hex_5b.hex_3f.Thm_AutobidInapprox_seq_revenue_le_M_welfare
-- name    : AutobidInapprox.seq_revenue_le_M_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:52:51.598134+00:00
-- url     : https://prove2.me/theorems/5b3f5a75-a29f-5b2d-8114-d576ccd07a00
-- title:
--   Sequence revenue is at most $M$ times welfare
-- statement:
--   This lemma bounds the revenue of every second-price sequence by $M$ times its welfare, using only Items 1-3 of Definition 4.1 (pp. 18-19) and the principle behind bound (18): a winner never pays more than its own bid.
--
--   Consider an autobidding instance with nonnegative values $v_{ij}\ge 0$ and multiplier cap $M$. Let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$ satisfy Items 1-3 of Definition 4.1: multipliers in $[1,M]$, allocations in $[0,1]$, only top bidders win, and every item is fully allocated. Then
--   $$\frac1T\sum_{t=1}^T\mathrm{Revenue}(\boldsymbol m^{(t)})\ \le\ M\cdot\frac1T\sum_{t=1}^T\mathrm{Wel}(\boldsymbol x^{(t)}) .$$
--
--   Together with the [RoS bound](p2m:theorem/d540e5b0-2b1a-5b9f-9090-47bb9394c062) $\mathrm{Revenue}\le\mathrm{Wel}+|N|\beta$, this gives
--   $$\mathrm{Revenue}\le\min\{M\cdot\mathrm{Wel},\ \mathrm{Wel}+|N|\beta\}$$
--   for sequences satisfying the $\beta$-approximate time-average RoS constraints.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1 (pp. 18-19), Items 1-3; cf. the argument for (18) on p. 35 ('when it wins a positive fraction of that item its price is at most' its bid)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue is at most `M` times welfare** (arXiv:2602.09110v1, Definition 4.1, Items 1-2,
pp. 18-19; cf. the argument for (18), p. 35: a winner never pays more than its own bid). With
nonnegative values, in every round of a second-price sequence each winner pays per unit at most its
bid `m_i v_{ij} ≤ M v_{ij}`; hence the average revenue is at most `M` times the average welfare. -/
theorem seq_revenue_le_M_welfare {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hv : ∀ i j, 0 ≤ I.val i j)
    (h : I.IsAuctionSeq T m x) :
    I.seqRevenue T m x ≤ I.M * I.seqWelfare T x := by
  sorry

end AutobidInapprox
