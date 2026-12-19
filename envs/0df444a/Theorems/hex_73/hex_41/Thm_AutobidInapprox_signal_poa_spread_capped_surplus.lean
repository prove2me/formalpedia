-- Prove2me | Theorems.hex_73.hex_41.Thm_AutobidInapprox_signal_poa_spread_capped_surplus
-- name    : AutobidInapprox.signal_poa_spread_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:36:11.337876+00:00
-- url     : https://prove2.me/theorems/73414403-ca04-5be0-b80e-7de013b8ee7b
-- title:
--   Signals and multiplier spread: $(\kappa-\gamma)\mathrm{OPT}+(\kappa-1)\,\mathrm{cs}\le(2\kappa-1-\gamma\kappa)\mathrm{Wel}$
-- statement:
--   This result refines the price-of-anarchy bound under approximate-signal reserves by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Consider an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $\gamma\le1$ (Definition 3.16). Assume multipliers with $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   (\kappa-\gamma)\,\sup_{x^*}\mathrm{Wel}(x^*)+(\kappa-1)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})\;\le\;(2\kappa-1-\gamma \kappa)\,\mathrm{Wel}(x).
--   $$
--
--   Each capped autobidder's surplus is nonnegative, so dropping the surplus term recovers the bound $(\kappa-\gamma)\,\mathrm{OPT}\le(2\kappa-1-\gamma\kappa)\,\mathrm{Wel}$. For $\kappa\to\infty$ the factor tends to $2-\gamma$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the 2 - gamma price-of-anarchy discussion (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Capped-surplus refinement of the multiplier-spread price of anarchy under γ-signal reserves**
(Definition 3.16, p. 17, and the `2 − γ` bound discussed on p. 18 of arXiv:2602.09110v1, with the
maximal pacing condition of Definition 2.1, Item 5, p. 8). At an autobidding equilibrium with
γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values, every item fully allocated,
and multipliers with `m_i ≤ κ m_{i'}` for all `i, i'`, writing `p_{ij}` for the price paid by `i` on
item `j`,
`(κ − γ) · sup Wel(x*) + (κ − 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij}) ≤ (2κ − 1 − γκ) · Wel(x)`. -/
theorem signal_poa_spread_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (κ - γ) * I.optAllocWelfare +
      (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * κ - 1 - γ * κ) * I.welfare x := by
  sorry

end AutobidInapprox
