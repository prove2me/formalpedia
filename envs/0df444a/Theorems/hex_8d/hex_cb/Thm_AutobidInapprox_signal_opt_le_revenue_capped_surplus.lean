-- Prove2me | Theorems.hex_8d.hex_cb.Thm_AutobidInapprox_signal_opt_le_revenue_capped_surplus
-- name    : AutobidInapprox.signal_opt_le_revenue_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:38:50.258466+00:00
-- url     : https://prove2.me/theorems/8dcbe328-a844-5f90-8cc1-d8fb440412f8
-- title:
--   $\mathrm{OPT}\le(2-\gamma)\,\mathrm{Rev}+(1-\gamma)\,\mathrm{cs}$ under $\gamma$-signals
-- statement:
--   This result is a revenue guarantee at equilibrium under approximate-signal reserves, refined by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Consider an instance with nonnegative values and cap $M$ whose reserve prices are $\gamma$-approximate signals with $\gamma\le1$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2-\gamma)\,\mathrm{Rev}(m,x)+(1-\gamma)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Consequence.** If the autobidders at the cap keep no surplus (for instance, if no autobidder is at the cap), the equilibrium revenue is at least $\mathrm{OPT}/(2-\gamma)$. This is much stronger than the general guarantee $\mathrm{Rev}\ge\gamma\,\mathrm{OPT}$; even without informative signals ($\gamma=0$) it gives $\mathrm{Rev}\ge\mathrm{OPT}/2$. The revenue inapproximability gadgets therefore have to rely on autobidders at the cap that keep a large surplus.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the revenue/welfare bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus under γ-signal reserves** (Definition 3.16, p. 17,
and the revenue and welfare bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with the maximal
pacing condition of Definition 2.1, Item 5, p. 8). At an autobidding equilibrium with
γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values and every item fully
allocated, writing `p_{ij}` for the price paid by `i` on item `j`,
`sup Wel(x*) ≤ (2 − γ) · Rev(m, x) + (1 − γ) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`.
In particular, if the autobidders at the cap keep no surplus, the revenue is at least
`OPT / (2 − γ)`. -/
theorem signal_opt_le_revenue_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare ≤
      (2 - γ) * I.revenue m x + (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
