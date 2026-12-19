-- Prove2me | Theorems.hex_4f.hex_ee.Thm_AutobidInapprox_equilibrium_optima_attained
-- name    : AutobidInapprox.equilibrium_optima_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:36:14.475475+00:00
-- url     : https://prove2.me/theorems/4fee5728-cd63-59d6-8357-6081ed2dfa50
-- title:
--   Revenue- and welfare-optimal (and worst) autobidding equilibria exist
-- statement:
--   The benchmarks of the paper — the revenue-optimal and welfare-optimal autobidding equilibria (Theorems 3.10 and 3.14) and the worst equilibria in the price of anarchy (2) — are maxima and minima over the set of equilibria. This result shows that these extrema are attained.
--
--   **Setting.** Consider $n$ autobidders and $k$ items sold in parallel second-price auctions without reserve prices. Values satisfy $v_{ij} \ge 0$, and multipliers are capped at $M \ge 1$. For a pair $(\boldsymbol m, \boldsymbol x)$ the revenue and the welfare are
--   $$
--   \mathrm{Rev}(\boldsymbol m, \boldsymbol x) = \sum_i \sum_j x_{ij}\, p_{ij}, \qquad \mathrm{Wel}(\boldsymbol x) = \sum_i \sum_j x_{ij}\, v_{ij} ,
--   $$
--   where $p_{ij} = \max_{i' \ne i} m_{i'} v_{i'j}$.
--
--   **Statement.** Among all autobidding equilibria (Definition 2.1):
--
--   1. some equilibrium maximizes the revenue;
--   2. some equilibrium minimizes the revenue;
--   3. some equilibrium maximizes the welfare;
--   4. some equilibrium minimizes the welfare.
--
--   **Role.** Existence of equilibria ([Proposition 2.4](p2m:theorem/209e0ad4-0046-5d74-99a7-4eaf84bfb471)) makes each of these optimization problems feasible. This result shows that the set of equilibria is compact and both objectives are continuous, so "the revenue-optimal equilibrium" and "the worst equilibrium" are well defined: approximation ratios are taken against an attained optimum, not a supremum.
--
--   **Formalization Note.** The instance is assumed `Valid` (nonnegative values, `M ≥ 1`) and `NoReserve`. Revenue and welfare are `Instance.revenue` and `Instance.welfare`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 2 (pp. 7-8): revenue-/welfare-optimal equilibria, price of anarchy (2), Proposition 2.4; Theorems 3.10, 3.14

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

namespace AutobidInapprox

/-- **Optimal autobidding equilibria exist** (arXiv:2602.09110v1, Section 2, pp. 7-8: the
revenue-optimal and welfare-optimal equilibria compared against in Theorems 3.10 and 3.14, and the
worst equilibria in the price of anarchy (2), p. 8). For an instance without reserve prices, with
nonnegative values and `M ≥ 1`, the maximum and the minimum of the revenue and of the welfare over
all autobidding equilibria (Definition 2.1) are attained. -/
theorem equilibrium_optima_attained {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) :
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.revenue m' x' ≤ I.revenue m x) ∧
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.revenue m x ≤ I.revenue m' x') ∧
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.welfare x' ≤ I.welfare x) ∧
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.welfare x ≤ I.welfare x') := by
  sorry

end AutobidInapprox
