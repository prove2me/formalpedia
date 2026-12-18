-- Prove2me | Theorems.hex_49.hex_95.Thm_WaterFillingMinimax_proposition_4
-- name    : WaterFillingMinimax.proposition_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:27.627249+00:00
-- url     : https://prove2.me/theorems/49954db4-7128-5358-9520-c2e8b048b4cf
-- title:
--   Proposition 4 — prefix-sum domination with equal totals gives $Hx\succeq Hy$
-- statement:
--   Let $x,y\in\mathbb R^n_{\ge0}$ with $x([n])=y([n])$. If $x([k])\le y([k])$ for every $k\in[n]$, where $x([k])=\sum_{i\le k}x(i)$ is the prefix sum of the unsorted vector, then $Hy\preceq Hx$.
--
--   Differences from the source:
--   - encoding: x([n]) = y([n]) = q → Σ x = Σ y (q left implicit); reason: q is only a name for the common total
--   - encoding: H(i, j) = 1{i ≥ j}/(n − j + 1) (1-based) → harmonicMatrix n (0-based); prefix sums over indices < k; reason: index shift; same matrix and prefix sums
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Proposition 4, p. 20

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Proposition 4** (`H` is a Majorizing Transform; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Proposition 4, p. 20).
Fix `x, y ∈ ℝⁿ_{≥0}` with `x([n]) = y([n]) = q`. If `x([k]) ≤ y([k])` for all `k ∈ [n]`, then
`Hx ⪰ Hy`.

Formalization Note: `x([k]) = Σ_{i ≤ k} x(i)` is the prefix sum of the unsorted vector (0-based:
the entries with index `< k`); the common total `q` is left implicit as `Σ x = Σ y`. `Hx ⪰ Hy` is
`Majorized (H y) (H x)`. -/
theorem proposition_4 {n : ℕ} (x y : Fin n → ℝ) (hx : Nonneg x) (hy : Nonneg y)
    (hsum : ∑ i, x i = ∑ i, y i)
    (hpre : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), x i ≤
        ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), y i) :
    Majorized ((harmonicMatrix n).mulVec y) ((harmonicMatrix n).mulVec x) := by sorry

end WaterFillingMinimax
