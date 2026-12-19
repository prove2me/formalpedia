-- Prove2me | Theorems.hex_d3.hex_a5.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_spread
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:29:01.638138+00:00
-- url     : https://prove2.me/theorems/d3a59878-a950-5ad2-baad-0523102d8ec7
-- title:
--   Sequence welfare loss at most $(1-1/\kappa)$ times average revenue under spread $\kappa$
-- statement:
--   Let $I$ be an instance with nonnegative values and at least one autobidder. Consider $T\ge1$ rounds of second-price auctions $(m^{(t)},x^{(t)})_{t=1}^T$ satisfying Items 1–3 of Definition 4.1: multipliers lie in $[1,M]$, only highest bidders win, and every item is fully allocated. Suppose that in every round the multipliers have spread at most $\kappa$, meaning $m^{(t)}_i\le\kappa\,m^{(t)}_{i'}$ for all autobidders $i,i'$. Write
--
--   $$
--   \overline{\mathrm{Wel}}=\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\qquad\text{and}\qquad\overline{\mathrm{Rev}}=\frac1T\sum_{t=1}^T\mathrm{Rev}(m^{(t)},x^{(t)}).
--   $$
--
--   Then
--
--   $$
--   \kappa\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\overline{\mathrm{Wel}}\Bigr)\;\le\;(\kappa-1)\,\overline{\mathrm{Rev}}.
--   $$
--
--   No return-on-spend constraint is needed. Since multipliers lie in $[1,M]$, $\kappa=M$ is always admissible and recovers the cap version. If all autobidders use the same multiplier in every round ($\kappa=1$), the sequence achieves optimal welfare on average.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 Items 1-3 (pp. 18-19), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss of a sequence under multiplier spread `κ`** (the accounting of Proposition 2.6,
arXiv:2602.09110v1, Section A.1, p. 26, applied round by round to Items 1-3 of Definition 4.1,
pp. 18-19). For any `T ≥ 1` rounds of second-price auctions with multipliers in `[1, M]` in which
only highest bidders win and every item is fully allocated, on an instance with nonnegative values
and at least one autobidder, suppose that in every round the multipliers have spread at most `κ`
(`m^{(t)}_i ≤ κ · m^{(t)}_{i'}`). Then
`κ · (sup_{x*} Wel(x*) − (1/T) Σ_t Wel(x^{(t)})) ≤ (κ − 1) · (1/T) Σ_t Rev^{(t)}`. No RoS constraint
is needed; `κ = M` recovers `seq_welfare_loss_le_revenue_cap`. -/
theorem seq_welfare_loss_le_revenue_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) (κ : ℝ)
    (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * (I.optAllocWelfare - I.seqWelfare T x) ≤ (κ - 1) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
