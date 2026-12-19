-- Prove2me | Theorems.hex_b0.hex_5f.Thm_AutobidInapprox_opt_le_revenue_value_ratio_capped_surplus
-- name    : AutobidInapprox.opt_le_revenue_value_ratio_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:52:56.761774+00:00
-- url     : https://prove2.me/theorems/b05f09b5-8c98-5033-93b7-a6e2f1e96ce4
-- title:
--   Value ratio $\rho$: $\rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Rev}+\rho\,\mathrm{cs}$
-- statement:
--   This result gives an equilibrium revenue guarantee with parameter $\rho$, refined by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) of an instance without reserve prices, with nonnegative values and cap $M$, whose values on every item are within a factor $\rho\ge1$ ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$). Let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   \rho\cdot\sup_{x^*}\mathrm{Wel}(x^*)\le(2\rho-1)\,\mathrm{Rev}(m,x)+\rho\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Consequence.** If the capped autobidders keep no surplus, the revenue is at least $\mathrm{OPT}/(2-1/\rho)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus, value ratio version** (Definition 2.1, Items 4-5,
p. 8, and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values whose values on every item are within a factor `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`),
writing `p_{ij}` for the price paid by `i` on item `j`,
`ρ · sup Wel(x*) ≤ (2ρ − 1) · Rev(m, x) + ρ Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem opt_le_revenue_value_ratio_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.revenue m x + ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
