-- Prove2me | Theorems.hex_95.hex_a7.Thm_AutobidInapprox_welfare_loss_le_revenue_value_ratio
-- name    : AutobidInapprox.welfare_loss_le_revenue_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:28:48.81063+00:00
-- url     : https://prove2.me/theorems/95a798ec-bd9d-5e31-910f-a17afdc81ca9
-- title:
--   Welfare loss at most $(1-1/\rho)$ times revenue under per-item value ratio $\rho$
-- statement:
--   Let $I$ be an instance with nonnegative values, no reserve prices, and at least one autobidder. Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Then every autobidding equilibrium $(m,x)$ (Definition 2.1) satisfies
--
--   $$
--   \rho\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\mathrm{Wel}(x)\Bigr)\;\le\;(\rho-1)\,\mathrm{Rev}(m,x).
--   $$
--
--   The welfare lost at equilibrium is at most a $(1-1/\rho)$ fraction of the revenue. Combined with $\mathrm{Rev}\le\mathrm{Wel}$, which follows from the RoS constraints, this gives the price-of-anarchy bound $2-1/\rho$. When all positive values on each item coincide ($\rho=1$), every equilibrium is optimal.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss versus revenue under bounded per-item value ratio** (the accounting of
Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). On an instance with nonnegative
values, no reserve prices and at least one autobidder, whose values on every item are within a factor
`ρ ≥ 1` of every positive value (`v_{i'j} ≤ ρ · v_{ij}` whenever `v_{ij} > 0`), every autobidding
equilibrium `(m, x)` satisfies `ρ · (sup_{x*} Wel(x*) − Wel(x)) ≤ (ρ − 1) · Rev(m, x)`. -/
theorem welfare_loss_le_revenue_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤ (ρ - 1) * I.revenue m x := by
  sorry

end AutobidInapprox
