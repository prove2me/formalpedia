-- Prove2me | Theorems.hex_ad.hex_e1.Thm_AutobidInapprox_signal_opt_le_revenue_value_ratio_capped_surplus
-- name    : AutobidInapprox.signal_opt_le_revenue_value_ratio_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:39.808619+00:00
-- url     : https://prove2.me/theorems/ade10647-17c8-5de2-b774-fe78dd10e3eb
-- title:
--   Signals, value ratio $\rho$: $(\rho-\gamma)\mathrm{OPT}\le(2\rho-1-\gamma\rho)\mathrm{Rev}+\rho(1-\gamma)\,\mathrm{cs}$
-- statement:
--   This result gives an equilibrium revenue guarantee under approximate-signal reserves with parameter $\rho$, refined by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Consider an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $\gamma\le1$ (Definition 3.16), and assume values on every item within a factor $\rho\ge1$ ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$). Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   (\rho-\gamma)\,\sup_{x^*}\mathrm{Wel}(x^*)\le(2\rho-1-\gamma\rho)\,\mathrm{Rev}(m,x)+\rho(1-\gamma)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Consequence.** If the capped autobidders keep no surplus, the revenue is at least $\frac{\rho-\gamma}{2\rho-1-\gamma\rho}\,\mathrm{OPT}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus under γ-signal reserves, value ratio version**
(Definition 3.16, p. 17, and the bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with the
maximal pacing condition of Definition 2.1, Item 5, p. 8). At an autobidding equilibrium with
γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values, every item fully allocated
and values on every item within a factor `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`), writing `p_{ij}` for the price paid by `i` on item `j`,
`(ρ − γ) · sup Wel(x*) ≤ (2ρ − 1 − γρ) · Rev(m, x) + ρ (1 − γ) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem signal_opt_le_revenue_value_ratio_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (ρ - γ) * I.optAllocWelfare ≤
      (2 * ρ - 1 - γ * ρ) * I.revenue m x + ρ * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
