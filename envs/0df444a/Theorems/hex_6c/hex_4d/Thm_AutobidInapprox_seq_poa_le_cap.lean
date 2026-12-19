-- Prove2me | Theorems.hex_6c.hex_4d.Thm_AutobidInapprox_seq_poa_le_cap
-- name    : AutobidInapprox.seq_poa_le_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:15:01.67205+00:00
-- url     : https://prove2.me/theorems/6c4dc125-2fb0-58ec-ad49-15c065409d0e
-- title:
--   Auction sequences lose at most a factor $M$: $\mathrm{OPT}\le M\cdot\overline{\mathrm{Wel}}$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$, $T\ge1$, satisfy Items 1-3 of Definition 4.1:
--
--   - multipliers lie in $[1,M]$;
--   - in each round only highest bidders win;
--   - every item is fully allocated.
--
--   Then
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)\;\le\;M\cdot\frac1T\sum_{t=1}^T\mathrm{Wel}\bigl(x^{(t)}\bigr).
--   $$
--
--   No RoS constraint is needed. Every sequence of second-price outcomes with capped multipliers achieves at least a $1/M$ fraction of the optimal welfare, because each winner $w$ of item $j$ satisfies $Mv_{wj}\ge m^{(t)}_wv_{wj}\ge\max_iv_{ij}$. For sequences that also satisfy the exact time-average RoS constraints, this complements the bound $\mathrm{OPT}\le2\,\overline{\mathrm{Wel}}$. For caps $M<2$ the welfare-maximization problems for sequences of Section 4 therefore cannot have a gap larger than $M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Items 1-3 of Definition 4.1 (pp. 18-19), welfare benchmark of Section 2 (pp. 7-9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Sequences lose at most a factor `M` of the optimal welfare** (Items 1-3 of Definition 4.1,
arXiv:2602.09110v1, pp. 18-19, and the welfare benchmark of Section 2). For any `T ≥ 1` rounds of
second-price auctions with multipliers in `[1, M]` in which only highest bidders win and every item is
fully allocated, on an instance with nonnegative values and at least one autobidder,
`sup_{x*} Wel(x*) ≤ M · (1/T) Σ_t Wel(x^{(t)})`. No RoS constraint is needed. -/
theorem seq_poa_le_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) :
    I.optAllocWelfare ≤ I.M * I.seqWelfare T x := by
  sorry

end AutobidInapprox
