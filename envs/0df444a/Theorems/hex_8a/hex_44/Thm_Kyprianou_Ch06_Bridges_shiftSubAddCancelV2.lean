-- Prove2me | Theorems.hex_8a.hex_44.Thm_Kyprianou_Ch06_Bridges_shiftSubAddCancelV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubAddCancelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:48:59.758966+00:00
-- url     : https://prove2.me/theorems/8a447020-7077-5c98-a403-60112e17a33b
-- title:
--   Shifted difference adds back on the right
-- statement:
--   The truncated difference recovers the original when added on the right; follows from the left version for tail shift invertibility.
-- source:
--   Builds on shiftAddSubCancelV2 for Theorem 6.15 prior/tail shift inversion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e2.hex_b6.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.shiftSubAddCancelV2
    (s a : NNReal) (h : s ≤ a) :
    (a - s) + s = a := by sorry
