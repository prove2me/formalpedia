-- Prove2me | Theorems.hex_9e.hex_7e.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_value_ratio
-- name    : AutobidInapprox.welfare_loss_le_inefficient_revenue_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:42:46.678081+00:00
-- url     : https://prove2.me/theorems/9e7e4588-5f3f-5e7e-b00a-b208264a0dcb
-- title:
--   $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\cdot$ revenue on inefficient pairs
-- statement:
--   This result bounds the welfare loss of an autobidding equilibrium by the revenue collected on inefficiently allocated pairs, refined by the value ratio.
--
--   Let $(m,x)$ be an autobidding equilibrium on a valid instance without reserve prices. Suppose the positive values on each item are within a factor $\rho\ge1$ of each other: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\rho-1)\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{ij}\,p_{ij},
--   $$
--
--   where $p_{ij}$ is the second price paid by $i$ on item $j$.
--
--   Only the revenue from pairs where the winner does not value the item most enters the bound. This refines both:
--
--   - the value-ratio revenue bound $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Rev}$;
--   - the inefficient-revenue bound $\mathrm{OPT}-\mathrm{Wel}\le\sum_{\text{ineff}}x_{ij}p_{ij}$, which is the case $\rho\to\infty$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio welfare loss is bounded by the revenue on inefficient pairs** (Definition 2.1,
p. 8, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9, and its proof in
Section A.1, p. 26). Let `(m, x)` be an autobidding equilibrium on a valid no-reserve instance
whose positive values on each item are within a factor `ρ ≥ 1` of each other. Then
`ρ (OPT - Wel(x)) ≤ (ρ - 1) Σ_{(i,j) : v_{ij} < max_{i'} v_{i'j}} x_{ij} p_{ij}`. -/
theorem welfare_loss_le_inefficient_revenue_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  sorry

end AutobidInapprox
