-- Prove2me | Theorems.hex_bf.hex_83.Thm_Kyprianou_Ch06_Bridges_ofRealLtTopV2
-- name    : Kyprianou.Ch06.Bridges.ofRealLtTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:28:23.260895+00:00
-- url     : https://prove2.me/theorems/bf83fc2e-142a-5611-8c82-68b038375d6a
-- title:
--   Every ofReal is finite
-- statement:
--   Any real ofReal is strictly below top, giving n Einf finiteness from n Einf = ofReal q.
-- source:
--   Needed for Theorem 6.15 stopped-measure characterisation n Einf < top.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.ofRealLtTopV2
    (q : Real) :
    ENNReal.ofReal q < ⊤ := by sorry
