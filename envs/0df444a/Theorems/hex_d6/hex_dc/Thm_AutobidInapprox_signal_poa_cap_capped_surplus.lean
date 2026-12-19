-- Prove2me | Theorems.hex_d6.hex_dc.Thm_AutobidInapprox_signal_poa_cap_capped_surplus
-- name    : AutobidInapprox.signal_poa_cap_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:23:42.91649+00:00
-- url     : https://prove2.me/theorems/d6dce216-7266-5bc0-b2e1-66e48bf179d7
-- title:
--   Signals and cap: $(M-\gamma)\mathrm{OPT}+(M-1)\,\mathrm{cs}\le(2M-1-\gamma M)\mathrm{Wel}$
-- statement:
--   This result combines three refinements of the price-of-anarchy bound: reserve prices given by approximate signals, the multiplier cap, and the surplus kept by the autobidders at the cap.
--
--   **Setting.** Consider an instance with nonnegative values and multiplier cap $M$. Its reserve prices are $\gamma$-approximate signals with $\gamma\le1$, meaning $\gamma v_{ij}\le s_{ij}\le v_{ij}$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   (M-\gamma)\,\sup_{x^*}\mathrm{Wel}(x^*)+(M-1)\sum_{i:\,m_i=M}\sum_j x_{ij}\,(v_{ij}-p_{ij})\;\le\;(2M-1-\gamma M)\,\mathrm{Wel}(x).
--   $$
--
--   **Consequences.**
--
--   1. Since every capped autobidder's surplus is nonnegative by its RoS constraint, dropping the surplus term recovers the bound $(M-\gamma)\,\mathrm{OPT}\le(2M-1-\gamma M)\,\mathrm{Wel}$.
--   2. For $M\to\infty$ the price-of-anarchy factor $\tfrac{2M-1-\gamma M}{M-\gamma}$ tends to $2-\gamma$, the bound recalled in Section 3.4.
--   3. For $\gamma=0$ the factor is $2-1/M$.
--
--   The extra term shows that every unit of surplus left with the capped autobidders tightens the bound.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the 2 - gamma price-of-anarchy discussion (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Capped-surplus refinement of the price of anarchy under γ-signal reserves and cap `M`**
(Definition 3.16, p. 17, and the `2 − γ` bound discussed on p. 18 of arXiv:2602.09110v1, with the
multiplier cap and maximal pacing of Definition 2.1, Items 4-5, p. 8). At an autobidding
equilibrium with γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values and
every item fully allocated, writing `p_{ij}` for the price paid by `i` on item `j`,
`(M − γ) · sup Wel(x*) + (M − 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij}) ≤ (2M − 1 − γM) · Wel(x)`. -/
theorem signal_poa_cap_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    (I.M - γ) * I.optAllocWelfare +
      (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * I.M - 1 - γ * I.M) * I.welfare x := by
  sorry

end AutobidInapprox
