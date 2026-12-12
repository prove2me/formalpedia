-- Prove2me | Theorems.hex_d7.hex_af.Thm_OV98_deltaMat_3_sym_boundary
-- name    : OV98.deltaMat_3_sym_boundary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:05.179725+00:00
-- url     : https://prove2.me/theorems/d7af1f12-9038-510e-87c8-43abe8262c6f
-- title:
--   Delta Mat 3 sym boundary: Exact 3x3 boundary identity derived directly from permMat, detMat, and phiTop:
-- statement:
--   Exact 3x3 boundary identity derived directly from permMat, detMat, and phiTop:
--       if detMat 3 M = 0, then deltaMat 3 M = 2 * (4 * S - 3 * D).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.deltaMat_3_sym_boundary` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1197-L1206

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.deltaMat_3_sym_boundary (d1 d2 d3 x y z : Int)
    (hdet : detMat 3 (sym3 d1 d2 d3 x y z) = 0) :
    deltaMat 3 (sym3 d1 d2 d3 x y z) =
    2 * (4 * (d1 * (z * z) + d2 * (y * y) + d3 * (x * x)) - 3 * (d1 * d2 * d3)) := by sorry
