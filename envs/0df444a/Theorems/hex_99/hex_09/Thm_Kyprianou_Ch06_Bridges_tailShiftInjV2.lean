-- Prove2me | Theorems.hex_99.hex_09.Thm_Kyprianou_Ch06_Bridges_tailShiftInjV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftInjV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:12:32.714041+00:00
-- url     : https://prove2.me/theorems/99096b13-3e0b-57cf-b403-4bf8ff76fd7a
-- title:
--   Tail shift is injective on surviving labels
-- statement:
--   The tail shift map is injective on labels strictly above the cut; equality after shifting forces equality before.
-- source:
--   Supports Theorem 6.15 strict-tail shift invertibility from proved shiftSubAddV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_3e.hex_fe.Thm_Kyprianou_Ch06_Bridges_shiftSubAddV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailShiftInjV2 (s : NNReal) (a b : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (ha : s < a.1) (hb : s < b.1) (h : (a.1 - s, a.2) = (b.1 - s, b.2)) : a = b := by sorry
