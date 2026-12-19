-- Prove2me | Theorems.hex_a1.hex_b4.Thm_AutobidInapprox_welfare_loss_le_overbidders_welfare_sharp
-- name    : AutobidInapprox.welfare_loss_le_overbidders_welfare_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:01:55.780117+00:00
-- url     : https://prove2.me/theorems/a1b465b7-3436-5da3-8f4b-e5198070e125
-- title:
--   The overbidder welfare-loss bound is asymptotically sharp
-- statement:
--   This result shows that the overbidder refinement of Proposition 2.6 is asymptotically sharp.
--
--   That refinement states: in an autobidding equilibrium $(m,x)$ of a no-reserve instance with nonnegative values,
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\le\sum_{i:\,m_i>1}\sum_jx_{ij}v_{ij}.
--   $$
--
--   **Claim.** For every cap $M>1$ there is a valid instance with two autobidders and two items, no reserves and cap $M$, together with an autobidding equilibrium $(m,x)$, such that
--
--   $$
--   \sum_{i:\,m_i>1}\sum_jx_{ij}v_{ij}=1\qquad\text{and}\qquad\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)=1-\frac1M .
--   $$
--
--   Letting $M\to\infty$, the ratio of the welfare loss to the overbidders' welfare tends to $1$, so the constant $1$ in the refinement cannot be lowered.
--
--   In the witness, autobidder 1 has values $(1/M,1-1/M)$ and multiplier $M$, and wins both items. Autobidder 2 has values $(1,0)$ and multiplier $1$.
--
--   **Formalization Note** The instance is over `Fin 2`, and the overbidder set is encoded by the indicator `if 1 < m i`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The overbidder bound is asymptotically sharp** (Definition 2.1, p. 8, and Proposition 2.6,
p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For every cap `M > 1` there is a
valid no-reserve instance with two autobidders and two items and an autobidding equilibrium `(m, x)`
in which the overbidders (autobidders with `m_i > 1`) accrue total welfare `1` while the welfare loss
is `sup_{x*} Wel(x*) - Wel(x) = 1 - 1/M`. Hence the constant `1` in
`OPT - Wel ≤ Σ_{i : m_i > 1} Σ_j x_{ij} v_{ij}` cannot be lowered. -/
theorem welfare_loss_le_overbidders_welfare_sharp (M : ℝ) (hM1 : 1 < M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      ∑ i, (if 1 < m i then ∑ j, x i j * I.val i j else 0) = 1 ∧
      I.optAllocWelfare - I.welfare x = 1 - 1 / M := by
  sorry

end AutobidInapprox
