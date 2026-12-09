-- Prove2me | Theorems.hex_aa.hex_69.Thm_DistanceKemeny_kemeny_pointwise_excess_identity
-- name    : DistanceKemeny.kemeny_pointwise_excess_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:08:04.552203+00:00
-- url     : https://prove2.me/theorems/aa691026-3e6c-502d-a130-f198c74cf21b
-- title:
--   Kemeny pointwise excess identity: Theorem 1 (Pointwise Kemeny Excess Identity):
-- statement:
--   Theorem 1 (Pointwise Kemeny Excess Identity):
--   For every nonzero scaled eigenvalue `d` at scale `M` (`d = M * partial_i`):
--     `M^2 - d * (2 * M - d) = (d - M)^2`,
--   i.e. dividing by `M * d`: `1 / partial_i - (2 - partial_i) = (partial_i - 1)^2 / partial_i`.
--   Summing over `i = 2..n` yields `K(W) = (n - 2) + sum_{i=2}^n (partial_i - 1)^2 / partial_i`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.kemeny_pointwise_excess_identity` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L23-L38

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.kemeny_pointwise_excess_identity (d M : Int) :
    M * M - d * (2 * M - d) = (d - M) * (d - M) := by sorry
