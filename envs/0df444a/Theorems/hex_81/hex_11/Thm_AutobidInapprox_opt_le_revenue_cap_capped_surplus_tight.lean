-- Prove2me | Theorems.hex_81.hex_11.Thm_AutobidInapprox_opt_le_revenue_cap_capped_surplus_tight
-- name    : AutobidInapprox.opt_le_revenue_cap_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:45:03.344045+00:00
-- url     : https://prove2.me/theorems/8111a020-b9e8-5523-a13e-382e061cc283
-- title:
--   Tightness: $M\,\mathrm{OPT}=(2M-1)\,\mathrm{Rev}+M\,\mathrm{cs}$
-- statement:
--   This result shows that the revenue form $M\cdot\mathrm{OPT}\le(2M-1)\,\mathrm{Rev}+M\cdot\mathrm{cs}$ of the cap-dependent price-of-anarchy bound is tight for every cap $M\ge1$. Here $\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})$ is the surplus of the autobidders at the cap.
--
--   **Claim.** For every $M\ge1$ there is a valid instance with two autobidders and two items, no reserve prices and cap $M$, together with an autobidding equilibrium $(m,x)$, such that
--
--   $$
--   \mathrm{Wel}(x)=1,\qquad\mathrm{Rev}(m,x)=1,\qquad\mathrm{cs}=0,\qquad\mathrm{OPT}=2-\tfrac1M,
--   $$
--
--   and hence
--
--   $$
--   M\cdot\mathrm{OPT}=(2M-1)\,\mathrm{Rev}+M\cdot\mathrm{cs}.
--   $$
--
--   In particular, the guarantee $\mathrm{Rev}\ge\mathrm{OPT}/(2-1/M)$, which holds whenever the capped autobidders keep no surplus, cannot be improved.
--
--   In the witness, autobidder 1 has values $(1/M,1-1/M)$ and multiplier $M$, and wins both items at total price $1$. Autobidder 2 has values $(1,0)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The bound `M · OPT ≤ (2M − 1) Rev + M · cs` is tight for every cap** (Definition 2.1,
Items 4-5, p. 8, and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every `M ≥ 1` there is a valid no-reserve instance with two autobidders and
two items, cap `M`, and an autobidding equilibrium of welfare `1`, revenue `1`, zero surplus for the
autobidders at the cap, and optimal welfare `2 − 1/M`, so that
`M · OPT = (2M − 1) · Rev + M Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem opt_le_revenue_cap_capped_surplus_tight (M : ℝ) (hM1 : 1 ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      I.welfare x = 1 ∧ I.revenue m x = 1 ∧ I.optAllocWelfare = 2 - 1 / M ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      I.M * I.optAllocWelfare =
        (2 * I.M - 1) * I.revenue m x + I.M * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
