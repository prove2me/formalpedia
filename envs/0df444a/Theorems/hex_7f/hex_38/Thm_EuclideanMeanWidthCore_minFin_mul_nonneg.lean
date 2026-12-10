-- Prove2me | Theorems.hex_7f.hex_38.Thm_EuclideanMeanWidthCore_minFin_mul_nonneg
-- name    : EuclideanMeanWidthCore.minFin_mul_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:21.613799+00:00
-- url     : https://prove2.me/theorems/7f389343-61ae-528f-9ac8-d5c6e765fdba
-- title:
--   Min Fin mul nonneg (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.minFin_mul_nonneg` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L297-L311

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.minFin_mul_nonneg (n : Nat) (f : Fin (n + 1) → Int) (c : Int) (hc : 0 ≤ c) :
    minFin n (fun i => c * f i) = c * minFin n f := by sorry
