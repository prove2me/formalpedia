-- Prove2me | Theorems.hex_6f.hex_46.Thm_WeightedHermitianSquareEnergy_odd_cycle_cosine_dominates_minst
-- name    : WeightedHermitianSquareEnergy.odd_cycle_cosine_dominates_minst
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:51:44.349908+00:00
-- url     : https://prove2.me/theorems/6f463296-40c9-5188-8d71-7d4ab4ca2407
-- title:
--   Odd cycle cosine dominates minst: Elementary polynomial threshold proving `2 cos(pi/k) / (1 + cos(pi/k)) > (k - 1)/k`
-- statement:
--   Elementary polynomial threshold proving `2 cos(pi/k) / (1 + cos(pi/k)) > (k - 1)/k`
--       for all odd cycles `k >= 5` using `cos(pi/k) >= 1 - (pi/k)^2 / 2 > 1 - 5/k^2`:
--       clearing denominator `k (2 k^2 - 5) > 0` reduces to
--         `2 k (k^2 - 5) > (k - 1)(2 k^2 - 5)  <=>  2 k^2 - 5 k - 5 > 0`,
--       which holds for every `k >= 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.odd_cycle_cosine_dominates_minst` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L242-L265

theorem WeightedHermitianSquareEnergy.odd_cycle_cosine_dominates_minst (k : Int) (hk : 4 <= k) :
    (k - 1) * (2 * (k * k) - 5) < 2 * k * (k * k - 5) := by sorry
