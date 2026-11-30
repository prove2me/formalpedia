-- Prove2me | Theorems.hex_68.hex_c2.Thm_NRR_measure_lt_of_compact_convex_ssubset
-- name    : NRR.measure_lt_of_compact_convex_ssubset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:04:18.812499+00:00
-- url     : https://prove2.me/theorems/68c22a36-22f7-5f76-9fdd-6497ff8bc92c
-- title:
--   NRR: measure lt of compact convex ssubset
-- statement:
--   **Strict area monotonicity for nested compact convex bodies.** If `C ⊂ D` with `C`, `D` compact
--   and convex and `D` of nonempty interior, then `C` has strictly smaller Lebesgue area than `D`.
--
--   The convexity of `C` (`hCconv`) is part of the intended interface but is not needed for the proof:
--   only the compactness (hence closedness) of `C` and the convexity and nonempty interior of `D`
--   enter the argument.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean#L38-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean#L38-L69

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
open NRR

theorem NRR.measure_lt_of_compact_convex_ssubset
    {C D : Set Plane}
    (hCcomp : IsCompact C) (hDcomp : IsCompact D)
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hCD : C ⊂ D)
    (hDint : (interior D).Nonempty) :
    (volume C).toReal < (volume D).toReal := by sorry
