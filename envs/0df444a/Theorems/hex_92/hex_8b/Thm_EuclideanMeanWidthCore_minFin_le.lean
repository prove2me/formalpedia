-- Prove2me | Theorems.hex_92.hex_8b.Thm_EuclideanMeanWidthCore_minFin_le
-- name    : EuclideanMeanWidthCore.minFin_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:41.461686+00:00
-- url     : https://prove2.me/theorems/928b6574-6e5b-5fd8-b113-47da1c408133
-- title:
--   Min Fin le (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.minFin_le` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L340-L355

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.minFin_le (n : Nat) (f : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    minFin n f ≤ f i := by sorry
