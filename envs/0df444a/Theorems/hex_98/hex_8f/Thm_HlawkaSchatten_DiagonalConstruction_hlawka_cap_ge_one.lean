-- Prove2me | Theorems.hex_98.hex_8f.Thm_HlawkaSchatten_DiagonalConstruction_hlawka_cap_ge_one
-- name    : HlawkaSchatten.DiagonalConstruction.hlawka_cap_ge_one
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T22:11:03.933405+00:00
-- url     : https://prove2.me/theorems/988f3d8e-3226-5b98-b0ce-aea0db2cda0f
-- title:
--   Lower bounds for the cyclic Hlawka constant and cap
-- statement:
--   For p > log 3 / log(3/2), the cyclic constant K is strictly greater than one. For 0 ≤ w₀ < 1/2 and q = p/(p−1), one has w₀(1/K)^q + (1−w₀)(2−1/K)^q ≥ 1.
-- source:
--   https://github.com/m66se/mathematical/issues/2256

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalConstruction.hlawka_cap_ge_one (p : ℝ) (hp : Real.log 3 / Real.log (3 / 2) < p)
    (w0 : ℝ) (hw : 0 ≤ w0) (hw' : w0 < 1 / 2) :
    1 < cyclicConstant p ∧
    1 ≤ w0 * (1 / cyclicConstant p) ^ (p / (p - 1)) +
      (1 - w0) * (2 - 1 / cyclicConstant p) ^ (p / (p - 1)) := by sorry
