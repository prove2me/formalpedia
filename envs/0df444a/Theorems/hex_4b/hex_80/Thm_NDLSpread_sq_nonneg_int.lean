-- Prove2me | Theorems.hex_4b.hex_80.Thm_NDLSpread_sq_nonneg_int
-- name    : NDLSpread.sq_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:13:19.875584+00:00
-- url     : https://prove2.me/theorems/4b8060fa-0afb-5389-bf51-d651aaa2f7f4
-- title:
--   Sq nonneg int: ! ### 1. Exact Sum-of-Squares Helpers over `Int`
-- statement:
--   ! ### 1. Exact Sum-of-Squares Helpers over `Int`
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.sq_nonneg_int` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L18-L24

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.sq_nonneg_int (x : Int) : 0 ≤ x * x := by sorry
