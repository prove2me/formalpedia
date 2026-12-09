-- Prove2me | Theorems.hex_7a.hex_6c.Thm_DistanceKemeny_equilateral_stability_pointwise_identity
-- name    : DistanceKemeny.equilateral_stability_pointwise_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:08:13.182916+00:00
-- url     : https://prove2.me/theorems/7a6cb228-9335-56e4-8d14-1e28e67a2bcd
-- title:
--   Equilateral stability pointwise identity: Theorem 2 (Exact Equilateral Stability Identity):
-- statement:
--   Theorem 2 (Exact Equilateral Stability Identity):
--   For scaled eigenvalue `d` and equilateral target `b / a = n / (n - 1)`:
--     `b^2 * M^2 - 2 * a * b * M * d + a^2 * d^2 = (a * d - b * M)^2`.
--   Dividing by `b^2 * M * d` and summing over `i = 2..n` yields
--     `K(W) - (n - 1)^2 / n = ((n - 1)^2 / n^2) * sum_{i=2}^n (partial_i - n/(n-1))^2 / partial_i`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.equilateral_stability_pointwise_identity` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L40-L65

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.equilateral_stability_pointwise_identity (a b d M : Int) :
    b * b * (M * M) - 2 * a * b * M * d + a * a * (d * d) = (a * d - b * M) * (a * d - b * M) := by sorry
