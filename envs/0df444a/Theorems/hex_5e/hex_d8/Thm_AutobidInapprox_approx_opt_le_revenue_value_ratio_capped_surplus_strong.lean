-- Prove2me | Theorems.hex_5e.hex_d8.Thm_AutobidInapprox_approx_opt_le_revenue_value_ratio_capped_surplus_strong
-- name    : AutobidInapprox.approx_opt_le_revenue_value_ratio_capped_surplus_strong
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:33:44.849183+00:00
-- url     : https://prove2.me/theorems/5ed809a9-902a-5fe6-80c4-943904e58d63
-- title:
--   Approximate equilibria: $\rho\,\mathrm{OPT}\le(2\rho-1)\mathrm{Rev}+\rho\,\mathrm{cs}+\rho\beta\,\mathrm{nc}$
-- statement:
--   This is a sharper revenue benchmark for approximate autobidding equilibria on instances with a bounded value ratio, written with the capped autobidders' surplus.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta<1$ on an instance without reserve prices and with nonnegative values. Suppose the positive values on each item are within a factor $\rho\ge1$ of each other. Write $\mathrm{hp}_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}$ for the highest competing bid. Define
--
--   $$
--   \mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-\mathrm{hp}_{ij}),\qquad \mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}\,\mathrm{hp}_{ij}.
--   $$
--
--   Here $\mathrm{cs}$ is the surplus of the autobidders at the cap, and $\mathrm{nc}$ is the payment of the others. Then
--
--   $$
--   \rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Rev}(x)+\rho\,\mathrm{cs}+\rho\,\beta\,\mathrm{nc}.
--   $$
--
--   Compared with the benchmark obtained from the argument of Proposition 2.6, it has a smaller coefficient on $\mathrm{Rev}$ ($2\rho-1$ rather than $2\rho-1+\beta$) and on $\mathrm{nc}$ ($\rho\beta$ rather than $\beta(3\rho-2+2\beta)$).
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A sharper value-ratio revenue benchmark for approximate equilibria, with capped surplus**
(Definition 2.5, p. 9, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9, and its
proof in Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`β < 1` on a no-reserve instance with nonnegative values whose positive values on each item are
within a factor `ρ ≥ 1` of each other. Write `cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - hp_{ij})`
for the surplus of the capped autobidders and `nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} hp_{ij}` for the
payments of the others. Then `ρ · OPT ≤ (2ρ - 1) Rev(x) + ρ cs + ρ β nc`. -/
theorem approx_opt_le_revenue_value_ratio_capped_surplus_strong {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.revenue m x +
        ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) +
        ρ * β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
