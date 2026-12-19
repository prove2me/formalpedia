-- Prove2me | Theorems.hex_7b.hex_61.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_revenue_value_ratio
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_revenue_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:40:44.867316+00:00
-- url     : https://prove2.me/theorems/7b619118-40ae-5139-98ae-8089528d25c5
-- title:
--   Sequences: $\rho(\mathrm{OPT}-\mathrm{SeqWel})\le(\rho-1)\cdot$ average inefficient competing bids
-- statement:
--   This result bounds the welfare loss of a sequence of second-price auctions by the competing bids paid on inefficiently allocated pairs, refined by the value ratio.
--
--   Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a sequence of second-price auctions: in every round the multipliers lie in $[1,M]$, the items are fully allocated, and only top bidders win. The instance has nonnegative values, and the positive values on each item are within a factor $\rho\ge1$ of each other. Write $\mathrm{hp}^{(t)}_{ij}=\max_{i'\ne i}m^{(t)}_{i'}v_{i'j}$ and $\mathrm{SeqWel}=\frac1T\sum_t\mathrm{Wel}(x^{(t)})$. Then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{SeqWel}\bigr)\le(\rho-1)\,\frac1T\sum_{t=1}^T\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x^{(t)}_{ij}\,\mathrm{hp}^{(t)}_{ij}.
--   $$
--
--   No RoS constraint is needed. The right-hand side involves only the competing bids on inefficient pairs, so this refines $\rho(\mathrm{OPT}-\mathrm{SeqWel})\le(\rho-1)\mathrm{SeqRev}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio welfare loss of auction sequences is bounded by the competing bids on inefficient
pairs** (Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6,
p. 9, and its proof in Section A.1, p. 26). Let `(m^{(t)}, x^{(t)})_{t=1}^T` be a sequence of
second-price auctions (Items 1-3 of Definition 4.1 in every round) on an instance with nonnegative
values whose positive values on each item are within a factor `ρ ≥ 1` of each other. Then
`ρ (OPT - SeqWel) ≤ (ρ - 1) (1/T) Σ_t Σ_{(i,j) : v_{ij} < max_{i'} v_{i'j}} x^{(t)}_{ij} hp^{(t)}_{ij}`,
where `hp^{(t)}_{ij} = max_{i' ≠ i} m^{(t)}_{i'} v_{i'j}`. -/
theorem seq_welfare_loss_le_inefficient_revenue_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (ρ - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0)) := by
  sorry

end AutobidInapprox
