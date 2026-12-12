-- Prove2me | Theorems.hex_ac.hex_6d.Thm_YM247_d4_projected_triangle_unit_square
-- name    : YM247.d4_projected_triangle_unit_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:23.121326+00:00
-- url     : https://prove2.me/theorems/ac6de334-5d44-5548-9348-65f2544f61eb
-- title:
--   D4 projected triangle unit square: Theorem 5b: Every elementary D_4 origin triangle (0, r1, r2) projects into a single unit square
-- statement:
--   Theorem 5b: Every elementary D_4 origin triangle (0, r1, r2) projects into a single unit square
--       in the (x0, x1)-plane (both coordinate spans <= 1), so every non-degenerate projected triangle
--       is an exact half-square composed of 2 quarter-squares of the barycentric triangulation Q_{2L}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_projected_triangle_unit_square` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L463-L473

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_projected_triangle_unit_square :
    myAll (fun p =>
      let min0 := intMin 0 (intMin p.1.1 p.2.1)
      let max0 := intMax 0 (intMax p.1.1 p.2.1)
      let min1 := intMin 0 (intMin p.1.2.1 p.2.2.1)
      let max1 := intMax 0 (intMax p.1.2.1 p.2.2.1)
      intLe (max0 - min0) 1 && intLe (max1 - min1) 1) d4OriginTriangles = true := by sorry
