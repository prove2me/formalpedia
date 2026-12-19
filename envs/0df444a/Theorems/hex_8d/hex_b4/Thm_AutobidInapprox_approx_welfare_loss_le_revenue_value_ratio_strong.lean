-- Prove2me | Theorems.hex_8d.hex_b4.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_value_ratio_strong
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue_value_ratio_strong
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:31:36.260125+00:00
-- url     : https://prove2.me/theorems/8db47232-10d7-57bc-9805-90eacfef036e
-- title:
--   Approximate equilibria: $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Rev}$, with no $\beta$ in the constant
-- statement:
--   This is a sharper bound comparing welfare loss with revenue for approximate autobidding equilibria on instances with a bounded value ratio.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta<1$ on an instance without reserve prices and with nonnegative values. Suppose the positive values on each item are within a factor $\rho\ge1$ of each other: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\rho-1)\,\mathrm{Rev}(x).
--   $$
--
--   The slack $\beta$ does not enter the constant. This improves the bound $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1+\beta)\mathrm{Rev}$ obtained by following the argument of Proposition 2.6. The constant $\rho-1$ is best possible already for exact equilibria.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A sharper value-ratio welfare-loss/revenue bound for approximate equilibria** (Definition 2.5,
p. 9, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9, and its proof in
Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `β < 1` on a
no-reserve instance with nonnegative values whose positive values on each item are within a factor
`ρ ≥ 1` of each other (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`). Then
`ρ (OPT - Wel(x)) ≤ (ρ - 1) Rev(x)`: the slack `β` does not enter the constant. -/
theorem approx_welfare_loss_le_revenue_value_ratio_strong {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤ (ρ - 1) * I.revenue m x := by
  sorry

end AutobidInapprox
