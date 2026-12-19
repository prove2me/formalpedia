-- Prove2me | Theorems.hex_89.hex_63.Thm_AutobidInapprox_single_minded_optimal
-- name    : AutobidInapprox.single_minded_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:03:40.390406+00:00
-- url     : https://prove2.me/theorems/8963ea0f-c42e-52db-884a-5c8b6213b0e7
-- title:
--   Equilibria are optimal when every autobidder values at most one item
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values $v_{ij}\ge0$, and no reserve prices. Assume every autobidder is *single-minded*: for each autobidder $i$ there is an item $j_i$ with $v_{ij}=0$ for all $j\ne j_i$. Then every autobidding equilibrium $(m,x)$ (Definition 2.1) is welfare-optimal:
--
--   $$
--   \mathrm{Wel}(x)=\sup_{x^*}\mathrm{Wel}(x^*)=\sum_j\max_iv_{ij}.
--   $$
--
--   In particular every equilibrium is optimal when there is a single item.
--
--   Every inefficiency of autobidding equilibria, including the factor-$2$ loss of Proposition 2.6 and the gadgets used in the reductions of Sections 3 and 4, therefore requires some autobidder that values at least two items. Such a bidder uses the value from one item to fund overpayment on another. The condition is sharp in this sense: the tight price-of-anarchy instances have one autobidder that values two items.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Equilibria are optimal when every autobidder values at most one item** (a boundary case of
Proposition 2.6, arXiv:2602.09110v1, p. 9, and its proof in Section A.1, p. 26). On an instance with
nonnegative values, no reserve prices and at least one autobidder, in which every autobidder `i` has
`v_{ij} = 0` for all items `j` except possibly one, every autobidding equilibrium `(m, x)` is
welfare-optimal: `Wel(x) = sup_{x*} Wel(x*)`. In particular this holds whenever there is a single
item. -/
theorem single_minded_optimal {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve)
    (hsm : ∀ i, ∃ j0, ∀ j, j ≠ j0 → I.val i j = 0) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    I.welfare x = I.optAllocWelfare := by
  sorry

end AutobidInapprox
