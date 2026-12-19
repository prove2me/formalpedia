-- Prove2me | Theorems.hex_53.hex_1c.Thm_AutobidInapprox_seq_revenue_le_welfare_add_min_slack_tight
-- name    : AutobidInapprox.seq_revenue_le_welfare_add_min_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:28:00.672595+00:00
-- url     : https://prove2.me/theorems/531c1f0e-df08-54dd-b607-da0bce1acd14
-- title:
--   Tightness of $SeqRev\le SeqWel+\sum_i\min(\beta,(M-1)W_i)$
-- statement:
--   This theorem shows that the combined revenue bound for second-price sequences (Definition 4.1),
--   $$\mathrm{SeqRev}\le\mathrm{SeqWel}+\sum_{i}\min\bigl(\beta,(M-1)W_i\bigr),\qquad W_i=\frac1T\sum_{t=1}^T\sum_jx^{(t)}_{ij}v_{ij},$$
--   is attained with equality, and that it can be strictly better than both of the separate bounds.
--
--   Fix a cap $M>2$, a slack $\beta>0$ and a horizon $T\ge1$. There exist a valid instance $I$ with three autobidders, two items, cap $M$ and no reserve prices, together with a $\beta$-approximate second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$, such that:
--
--   1. the combined bound holds with equality;
--   2. $\mathrm{SeqRev}<\mathrm{SeqWel}+|N|\,\beta$;
--   3. $\mathrm{SeqRev}<M\cdot\mathrm{SeqWel}$.
--
--   So, in general, neither the additive bound $\mathrm{SeqRev}\le\mathrm{SeqWel}+|N|\beta$ nor the multiplicative bound $\mathrm{SeqRev}\le M\,\mathrm{SeqWel}$ is tight where the combined bound is.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), revenue of a sequence (p. 19)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Tightness of the combined sequence revenue bound** (Definition 4.1, pp. 18-19, of
arXiv:2602.09110v1). For every cap `M > 2`, slack `β > 0` and horizon `T ≥ 1` there is a valid
instance with three autobidders, two items and no reserves, together with a `β`-approximate
second-price sequence, for which `SeqRev = SeqWel + Σ_i min(β, (M - 1) W_i)` holds with equality,
while both `SeqRev ≤ SeqWel + |N| β` and `SeqRev ≤ M · SeqWel` are strict. -/
theorem seq_revenue_le_welfare_add_min_slack_tight (M β : ℝ) (hM : 2 < M) (hβ : 0 < β) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : ℕ → Fin 3 → ℝ) (x : ℕ → Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqRevenue T m x = I.seqWelfare T x +
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) ∧
      I.seqRevenue T m x < I.seqWelfare T x + Fintype.card (Fin 3) * β ∧
      I.seqRevenue T m x < I.M * I.seqWelfare T x := by
  sorry

end AutobidInapprox
