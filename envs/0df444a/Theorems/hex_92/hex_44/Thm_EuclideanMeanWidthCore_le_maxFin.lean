-- Prove2me | Theorems.hex_92.hex_44.Thm_EuclideanMeanWidthCore_le_maxFin
-- name    : EuclideanMeanWidthCore.le_maxFin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:36.003225+00:00
-- url     : https://prove2.me/theorems/924492b3-ae76-5e73-87b4-6f215f944ab6
-- title:
--   Le max Fin (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.le_maxFin` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L323-L338

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.le_maxFin (n : Nat) (f : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    f i ≤ maxFin n f := by sorry
