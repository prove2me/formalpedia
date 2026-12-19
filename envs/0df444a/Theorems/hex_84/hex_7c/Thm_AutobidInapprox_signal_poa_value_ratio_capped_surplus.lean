-- Prove2me | Theorems.hex_84.hex_7c.Thm_AutobidInapprox_signal_poa_value_ratio_capped_surplus
-- name    : AutobidInapprox.signal_poa_value_ratio_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:35:54.252318+00:00
-- url     : https://prove2.me/theorems/847c5cb1-ed5f-55d9-89c0-8eb62dd44975
-- title:
--   Signals and value ratio: $(\rho-\gamma)\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1-\gamma\rho)\mathrm{Wel}$
-- statement:
--   This result refines the price-of-anarchy bound under approximate-signal reserves by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Consider an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $\gamma\le1$ (Definition 3.16). Assume values on every item within a factor $\rho\ge1$ of each other ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$). Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   (\rho-\gamma)\,\sup_{x^*}\mathrm{Wel}(x^*)+(\rho-1)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})\;\le\;(2\rho-1-\gamma \rho)\,\mathrm{Wel}(x).
--   $$
--
--   Each capped autobidder's surplus is nonnegative, so dropping the surplus term recovers the bound $(\rho-\gamma)\,\mathrm{OPT}\le(2\rho-1-\gamma\rho)\,\mathrm{Wel}$. For $\rho\to\infty$ the factor tends to $2-\gamma$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the 2 - gamma price-of-anarchy discussion (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Capped-surplus refinement of the value-ratio price of anarchy under γ-signal reserves**
(Definition 3.16, p. 17, and the `2 − γ` bound discussed on p. 18 of arXiv:2602.09110v1, with the
maximal pacing condition of Definition 2.1, Item 5, p. 8). At an autobidding equilibrium with
γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values, every item fully allocated,
and values on each item within a factor `ρ ≥ 1` of each other (`v_{i'j} ≤ ρ v_{ij}` whenever
`v_{ij} > 0`), writing `p_{ij}` for the price paid by `i` on item `j`,
`(ρ − γ) · sup Wel(x*) + (ρ − 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij}) ≤ (2ρ − 1 − γρ) · Wel(x)`. -/
theorem signal_poa_value_ratio_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (ρ - γ) * I.optAllocWelfare +
      (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * ρ - 1 - γ * ρ) * I.welfare x := by
  sorry

end AutobidInapprox
