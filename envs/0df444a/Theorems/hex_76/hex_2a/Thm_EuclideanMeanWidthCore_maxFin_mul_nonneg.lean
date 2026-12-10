-- Prove2me | Theorems.hex_76.hex_2a.Thm_EuclideanMeanWidthCore_maxFin_mul_nonneg
-- name    : EuclideanMeanWidthCore.maxFin_mul_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:12.737471+00:00
-- url     : https://prove2.me/theorems/762a53c5-1586-5bef-ac7d-9174945d12fa
-- title:
--   Max Fin mul nonneg (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.maxFin_mul_nonneg` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L281-L295

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.maxFin_mul_nonneg (n : Nat) (f : Fin (n + 1) → Int) (c : Int) (hc : 0 ≤ c) :
    maxFin n (fun i => c * f i) = c * maxFin n f := by sorry
