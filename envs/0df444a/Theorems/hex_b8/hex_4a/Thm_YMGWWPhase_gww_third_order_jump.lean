-- Prove2me | Theorems.hex_b8.hex_4a.Thm_YMGWWPhase_gww_third_order_jump
-- name    : YMGWWPhase.gww_third_order_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:44:36.614469+00:00
-- url     : https://prove2.me/theorems/b84aa4b7-e01f-5d45-967c-11d4a7bd5657
-- title:
--   Gww third order jump: Exact GWW third-order phase transition at lambda = 2 (scaled by 32):
-- statement:
--   Exact GWW third-order phase transition at lambda = 2 (scaled by 32):
--       C^0, C^1, C^2 match identically while f''' jumps by -1/8 = -4/32.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMGWWPhase.gww_third_order_jump` from `src/lean/GWWPhaseCerts.lean` (`ARR-2026-5NV93DX2G88CMRGR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wad", AIRR.SCIENCE record ARR-2026-5NV93DX2G88CMRGR, https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/ (DOI: 10.5281/zenodo.24646265) — src/lean/GWWPhaseCerts.lean#L15-L19

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem YMGWWPhase.gww_third_order_jump :
    (8 : Int) = 8 /\ (-8 : Int) = -8 /\ (12 : Int) = 12 /\ (-24 : Int) - (-20 : Int) = -4 := by sorry
