-- Prove2me | Theorems.hex_99.hex_63.Thm_EuclideanMeanWidthCore_sumInt_add
-- name    : EuclideanMeanWidthCore.sumInt_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:52:07.757997+00:00
-- url     : https://prove2.me/theorems/9963a380-27aa-5cd3-bfd7-ee98b5f6d58e
-- title:
--   Sum Int add (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.sumInt_add` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L40-L48

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.sumInt_add (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by sorry
