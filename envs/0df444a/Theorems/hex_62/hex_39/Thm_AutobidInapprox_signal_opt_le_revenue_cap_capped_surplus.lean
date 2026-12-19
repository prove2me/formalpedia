-- Prove2me | Theorems.hex_62.hex_39.Thm_AutobidInapprox_signal_opt_le_revenue_cap_capped_surplus
-- name    : AutobidInapprox.signal_opt_le_revenue_cap_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:47:27.354039+00:00
-- url     : https://prove2.me/theorems/6239b355-82df-563c-af85-2e364c783b50
-- title:
--   $(M-\gamma)\mathrm{OPT}\le(2M-1-\gamma M)\mathrm{Rev}+M(1-\gamma)\,\mathrm{cs}$ under $\gamma$-signals
-- statement:
--   This result gives an equilibrium revenue guarantee under approximate-signal reserves and multiplier cap $M$, refined by the surplus of the autobidders at the cap.
--
--   **Setting.** Consider an instance with nonnegative values and cap $M$ whose reserve prices are $\gamma$-approximate signals with $\gamma\le1$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   (M-\gamma)\,\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2M-1-\gamma M)\,\mathrm{Rev}(m,x)+M(1-\gamma)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Special cases.**
--
--   1. At $\gamma=0$ it is the bound $M\,\mathrm{OPT}\le(2M-1)\,\mathrm{Rev}+M\,\mathrm{cs}$.
--   2. Dividing by $M$ and letting $M\to\infty$ recovers $\mathrm{OPT}\le(2-\gamma)\,\mathrm{Rev}+(1-\gamma)\,\mathrm{cs}$.
--   3. When the capped autobidders keep no surplus, the revenue is at least $\frac{M-\gamma}{2M-1-\gamma M}\,\mathrm{OPT}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus under γ-signal reserves and cap `M`**
(Definition 3.16, p. 17, and the bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with the
multiplier cap and maximal pacing of Definition 2.1, Items 4-5, p. 8). At an autobidding equilibrium
with γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values and every item fully
allocated, writing `p_{ij}` for the price paid by `i` on item `j`,
`(M − γ) · sup Wel(x*) ≤ (2M − 1 − γM) · Rev(m, x) + M (1 − γ) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem signal_opt_le_revenue_cap_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    (I.M - γ) * I.optAllocWelfare ≤
      (2 * I.M - 1 - γ * I.M) * I.revenue m x + I.M * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
