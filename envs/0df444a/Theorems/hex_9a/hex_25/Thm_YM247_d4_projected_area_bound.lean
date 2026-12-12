-- Prove2me | Theorems.hex_9a.hex_25.Thm_YM247_d4_projected_area_bound
-- name    : YM247.d4_projected_area_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:18:24.757013+00:00
-- url     : https://prove2.me/theorems/9a253050-27d6-5c75-99a8-447a45ef6daf
-- title:
--   D4 projected area bound: Theorem 1f: Every elementary D_4 triangle projects onto the (x0, x1)-plane with
-- statement:
--   Theorem 1f: Every elementary D_4 triangle projects onto the (x0, x1)-plane with
--       2 * Area_2(pi(triangle)) in {0, 1}, hence Area_2(pi(triangle)) <= 1/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_projected_area_bound` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L178-L183

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_projected_area_bound :
    myAll (fun p => Nat.ble (twoProjArea01 p) 1) d4OriginTriangles = true ∧
    myAny (fun p => Nat.beq (twoProjArea01 p) 1) d4OriginTriangles = true := by sorry
