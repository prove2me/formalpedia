-- Prove2me | Theorems.hex_54.hex_6c.Thm_DistanceKemeny_kmm_exact_kemeny_excess_identity
-- name    : DistanceKemeny.kmm_exact_kemeny_excess_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:09:05.029734+00:00
-- url     : https://prove2.me/theorems/546ca284-ba77-52ff-813f-3068d91bf86f
-- title:
--   Kmm exact kemeny excess identity: Theorem 10: Exact integer numerator identity `K(K_{m, m}) - (2m - 2) = (m + 2) / (6m)`
-- statement:
--   Theorem 10: Exact integer numerator identity `K(K_{m, m}) - (2m - 2) = (m + 2) / (6m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.kmm_exact_kemeny_excess_identity` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L263-L281

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.kmm_exact_kemeny_excess_identity (m : Int) :
    3 * (3 * m - 2) + 2 * (2 * m - 2) * (3 * m - 2) - 6 * m * (2 * m - 2) = m + 2 := by sorry
