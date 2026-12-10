-- Prove2me | Theorems.hex_68.hex_55.Thm_EuclideanMeanWidthCore_sumInt_sub
-- name    : EuclideanMeanWidthCore.sumInt_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:52:17.358913+00:00
-- url     : https://prove2.me/theorems/68558c7a-d86f-52e5-ace3-1181dd3f83ec
-- title:
--   Sum Int sub (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.sumInt_sub` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L50-L58

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.sumInt_sub (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by sorry
