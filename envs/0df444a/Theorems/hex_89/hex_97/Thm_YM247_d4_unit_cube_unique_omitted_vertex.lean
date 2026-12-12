-- Prove2me | Theorems.hex_89.hex_97.Thm_YM247_d4_unit_cube_unique_omitted_vertex
-- name    : YM247.d4_unit_cube_unique_omitted_vertex
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:47.192162+00:00
-- url     : https://prove2.me/theorems/8997037d-8fb7-5752-b8c9-63371e620ee9
-- title:
--   D4 unit cube unique omitted vertex: Theorem 6c: Exhaustive verification of the unique omitted-vertex face-orbit bijection
-- statement:
--   Theorem 6c: Exhaustive verification of the unique omitted-vertex face-orbit bijection
--       inside every unit 3-cube of D_4 (64/64 parity configurations).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_unit_cube_unique_omitted_vertex` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L563-L566

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_unit_cube_unique_omitted_vertex : checkAllD4CubeCorners = true := by sorry
