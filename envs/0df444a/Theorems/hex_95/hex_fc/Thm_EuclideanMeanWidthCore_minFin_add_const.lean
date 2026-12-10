-- Prove2me | Theorems.hex_95.hex_fc.Thm_EuclideanMeanWidthCore_minFin_add_const
-- name    : EuclideanMeanWidthCore.minFin_add_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:03.689462+00:00
-- url     : https://prove2.me/theorems/95fcd9c1-05d2-5aba-88ba-763b0a602694
-- title:
--   Min Fin add const (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.minFin_add_const` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L273-L279

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.minFin_add_const (n : Nat) (f : Fin (n + 1) → Int) (c : Int) :
    minFin n (fun i => f i + c) = minFin n f + c := by sorry
