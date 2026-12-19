-- Prove2me | Theorems.hex_c6.hex_6e.Thm_AutobidInapprox_proposition_2_6_strict
-- name    : AutobidInapprox.proposition_2_6_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:42:28.999412+00:00
-- url     : https://prove2.me/theorems/c66e331b-e73c-55d9-b59e-08f3c9e721a5
-- title:
--   Strict price of anarchy: $\mathrm{OPT}<2\,\mathrm{Wel}(x)$ at every autobidding equilibrium
-- statement:
--   Let $I$ be an instance with $n$ autobidders and $k$ items, nonnegative values $v_{ij}\ge0$, and no reserve prices. Let $(m,x)$ be any autobidding equilibrium of $I$ (Definition 2.1). If the optimal welfare $\mathrm{OPT}=\sup_{x^*}\mathrm{Wel}(x^*)$ is positive, then
--
--   $$
--   \mathrm{OPT}<2\,\mathrm{Wel}(x).
--   $$
--
--   Proposition 2.6 gives the weak inequality $\mathrm{OPT}\le2\,\mathrm{Wel}(x)$. This theorem shows that the inequality is never an equality on an instance with positive optimal welfare. Combined with the instances of ratio $2/(1+\varepsilon)$ in the tightness theorem, the price of anarchy $2$ is a supremum but not a maximum: no single instance attains it.
--
--   The argument refines the proof of Proposition 2.6. Fix for each item a bidder $i^*_j$ of highest value. The optimal welfare is at most the welfare these bidders actually receive plus the prices paid by the other winners. That sum is at most $2\,\mathrm{Wel}(x)$ minus the welfare $B$ received by winners other than $i^*_j$. If $B>0$ the inequality is strict. If $B=0$, every such winner has value $0$ and bids $0$ as a top bidder, so all competing bids and prices on that item vanish, and $\mathrm{OPT}\le\mathrm{Wel}(x)<2\,\mathrm{Wel}(x)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9; Aggarwal et al. 2019) and its tightness discussion (p. 5)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The price-of-anarchy bound 2 is never attained** (strict form of Proposition 2.6,
arXiv:2602.09110v1, p. 9). On an instance with nonnegative values and no reserve prices, every
autobidding equilibrium `(m, x)` satisfies `sup_{x*} Wel(x*) < 2 · Wel(x)` as soon as the optimal
welfare is positive. Together with the instances whose ratio tends to `2` this shows that the
supremum `2` in Proposition 2.6 is not a maximum. -/
theorem proposition_2_6_strict {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hpos : 0 < I.optAllocWelfare) :
    I.optAllocWelfare < 2 * I.welfare x := by
  sorry

end AutobidInapprox
