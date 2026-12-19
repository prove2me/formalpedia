-- Prove2me | Theorems.hex_ba.hex_57.Thm_AutobidInapprox_seq_welfare_loss_le_revenue
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:15.099401+00:00
-- url     : https://prove2.me/theorems/ba5769e6-f900-5220-8bcf-3fac59802bf8
-- title:
--   Welfare loss of an auction sequence is at most its average revenue
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values, and let $(m^{(t)},x^{(t)})_{t=1}^T$, $T\ge1$, be a sequence of second-price auction outcomes satisfying Items 1-3 of Definition 4.1:
--
--   - multipliers lie in $[1,M]$;
--   - in each round only highest bidders win;
--   - every item is fully allocated.
--
--   Then
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)-\frac1T\sum_{t=1}^T\mathrm{Wel}\bigl(x^{(t)}\bigr)\;\le\;\frac1T\sum_{t=1}^T\mathrm{Rev}^{(t)},
--   $$
--
--   where $\mathrm{Rev}^{(t)}=\sum_i\sum_jx^{(t)}_{ij}p^{(t)}_j$ is the second-price revenue of round $t$.
--
--   In each round, every unit of an item that the top-value bidder does not win is paid for at a price at least that bidder's value. This is the first part of the chain of inequalities in the proof of Proposition 2.6 (Section A.1), and it holds without any RoS constraint. Combined with the time-average RoS constraints (Item 4 of Definition 4.1), which bound the average revenue by the average welfare plus $|N|\beta$, it gives the sequence price-of-anarchy bound $\mathrm{OPT}\le2\,\overline{\mathrm{Wel}}+|N|\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), proof of Proposition 2.6, Section A.1 (p. 26), applied to Items 1-3 of Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss of a sequence is at most its revenue** (the chain of inequalities in the proof of
Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, applied round by round to Items 1-3 of
Definition 4.1, pp. 18-19). For any `T ≥ 1` rounds of second-price auctions in which only highest
bidders win and every item is fully allocated, on an instance with nonnegative values and at least
one autobidder, the optimal welfare exceeds the average welfare by at most the average revenue:
`sup_{x*} Wel(x*) − (1/T) Σ_t Wel(x^{(t)}) ≤ (1/T) Σ_t Rev^{(t)}`. No RoS constraint is needed. -/
theorem seq_welfare_loss_le_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤ I.seqRevenue T m x := by
  sorry

end AutobidInapprox
