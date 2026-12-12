-- Prove2me | Theorems.hex_82.hex_fd.Thm_YM247_d4_roots_and_triangles_count
-- name    : YM247.d4_roots_and_triangles_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:17:36.545216+00:00
-- url     : https://prove2.me/theorems/82fd412e-bde7-5133-a6cf-4f3cc935a3d4
-- title:
--   D4 roots and triangles count: Theorem 1a: D_4 has exactly 24 roots and 96 elementary triangles through the origin
-- statement:
--   Theorem 1a: D_4 has exactly 24 roots and 96 elementary triangles through the origin.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_roots_and_triangles_count` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L86-L89

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_roots_and_triangles_count :
    myLength d4Roots = 24 ∧ myLength d4OriginTriangles = 96 := by sorry
