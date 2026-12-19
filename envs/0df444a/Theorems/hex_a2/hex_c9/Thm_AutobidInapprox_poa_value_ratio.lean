-- Prove2me | Theorems.hex_a2.hex_c9.Thm_AutobidInapprox_poa_value_ratio
-- name    : AutobidInapprox.poa_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:18:08.941578+00:00
-- url     : https://prove2.me/theorems/a2c97527-0289-54b8-9c03-d9680d82874e
-- title:
--   PoA at most $2-1/\rho$ when values on each item are within a factor $\rho$
-- statement:
--   Let $I$ be an instance with nonnegative values, no reserve prices, and at least one autobidder. Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value:
--
--   $$
--   v_{i'j}\;\le\;\rho\,v_{ij}\qquad\text{whenever }v_{ij}>0 .
--   $$
--
--   Then every autobidding equilibrium $(m,x)$ (Definition 2.1) satisfies
--
--   $$
--   \rho\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2\rho-1)\,\mathrm{Wel}(x),
--   $$
--
--   that is, its price of anarchy is at most $2-1/\rho$, regardless of the multipliers.
--
--   Proposition 2.6 bounds the price of anarchy by $2$. Here the improvement comes from the values rather than the multipliers: if every autobidder who values an item values it within a factor $\rho$ of its top value, the loss from misallocation is limited. The two-item example with values $(1/\rho,1-1/\rho)$ and $(1,0)$ satisfies the hypothesis and attains the bound. So the factor of $2$ in Proposition 2.6 is only approached on instances whose values on some item differ by a large factor, which is the situation created by the hardness gadgets.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The price of anarchy is controlled by the heterogeneity of values on each item** (refinement of
Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). On an instance with nonnegative
values, no reserve prices and at least one autobidder, suppose that on every item the positive values
are within a factor `ρ ≥ 1` of all values: `v_{i'j} ≤ ρ · v_{ij}` whenever `v_{ij} > 0`. Then every
autobidding equilibrium `(m, x)` satisfies `ρ · sup_{x*} Wel(x*) ≤ (2ρ − 1) · Wel(x)`, whatever the
multipliers. -/
theorem poa_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤ (2 * ρ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
