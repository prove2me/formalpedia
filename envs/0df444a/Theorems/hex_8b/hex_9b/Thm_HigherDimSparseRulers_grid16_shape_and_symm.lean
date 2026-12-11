-- Prove2me | Theorems.hex_8b.hex_9b.Thm_HigherDimSparseRulers_grid16_shape_and_symm
-- name    : HigherDimSparseRulers.grid16_shape_and_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:37:47.684677+00:00
-- url     : https://prove2.me/theorems/8b9b8931-97af-5ff2-a959-fa079424d897
-- title:
--   Grid16 shape and symm: Verify exact dimensions (`16 × 16`) and exact `y`-symmetry (`row = row.reverse`)
-- statement:
--   Verify exact dimensions (`16 × 16`) and exact `y`-symmetry (`row = row.reverse`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.grid16_shape_and_symm` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L248-L251

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.grid16_shape_and_symm :
    grid16.length = 16 ∧ grid16.all (fun r => r.length == 16 && r == r.reverse) = true := by sorry
