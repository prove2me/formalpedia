-- Prove2me | Theorems.hex_86.hex_68.Thm_EuclideanMeanWidthCore_sumInt_le
-- name    : EuclideanMeanWidthCore.sumInt_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:53.446983+00:00
-- url     : https://prove2.me/theorems/866880fd-5e15-510b-984b-c91efee9cb82
-- title:
--   Sum Int le (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.sumInt_le` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L79-L83

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.sumInt_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by sorry
