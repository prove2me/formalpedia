-- Prove2me | Theorems.hex_4b.hex_8c.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_revenue_value_ratio
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_revenue_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:37:45.245743+00:00
-- url     : https://prove2.me/theorems/4b8ca31d-7a98-52f0-8cf9-9c7f73164b42
-- title:
--   $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\sum_{\text{ineff}}x_{ij}\mathrm{hp}_{ij}$ for approximate equilibria
-- statement:
--   This result bounds the welfare loss of an approximate autobidding equilibrium by the competing bids paid on inefficiently allocated pairs, refined by the value ratio.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta<1$ on an instance with nonnegative values. Suppose the positive values on each item are within a factor $\rho\ge1$ of each other: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Write $\mathrm{hp}_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}$ for the highest competing bid. Then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\rho-1)\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{ij}\,\mathrm{hp}_{ij}.
--   $$
--
--   No assumption on reserve prices is needed. The right-hand side involves only pairs where the winner does not value the item most. Without reserves the competing bid is the price, so this refines $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Rev}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio welfare loss is bounded by the competing bids on inefficient pairs** (Definition
2.5, p. 9, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9, and its proof in
Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `β < 1` on an
instance with nonnegative values whose positive values on each item are within a factor `ρ ≥ 1` of
each other. Then
`ρ (OPT - Wel(x)) ≤ (ρ - 1) Σ_{(i,j) : v_{ij} < max_{i'} v_{i'j}} x_{ij} · max_{i' ≠ i} m_{i'} v_{i'j}`. -/
theorem approx_welfare_loss_le_inefficient_revenue_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) := by
  sorry

end AutobidInapprox
