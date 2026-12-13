-- Prove2me | Theorems.hex_d4.hex_80.Thm_OneWayFunctions_inversionProbability_nonneg
-- name    : OneWayFunctions.inversionProbability_nonneg
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T01:16:05.792212+00:00
-- url     : https://prove2.me/theorems/d48027f5-a86b-5aad-b416-99a7a6292667
-- title:
--   Inversion probability is nonnegative
-- statement:
--   The inversion probability is a nonnegative rational: it is a counting fraction (cardinality divided by 2^(n+coins)). A basic sanity property of the definition.
-- source:
--   https://lefttosolve.com/p/wpc-one-way-functions ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-one-way-functions.lean

import Mathlib
import Definitions.hex_c4.hex_27.Def_OWF_Defs

namespace OneWayFunctions
theorem inversionProbability_nonneg (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n coins : ℕ) :
    0 ≤ inversionProbability f invert n coins := by sorry
end OneWayFunctions
