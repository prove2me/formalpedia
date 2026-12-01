-- Prove2me | Theorems.hex_8e.hex_04.Thm_Kyprianou_Ch06_Bridges_excursionLabelShiftStrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.excursionLabelShiftStrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:32:48.464489+00:00
-- url     : https://prove2.me/theorems/8e0495dc-ef7a-5d64-b14d-77dde9e62431
-- title:
--   NNReal label order embeds strictly into WithTop v2
-- statement:
--   Strict order of NNReal local-time labels is preserved by the coercion to WithTop NNReal. Isolates the strict-tail cut used in canonicalExcursionStrictTailRegenerationV2.
-- source:
--   Needed for canonicalExcursionStrictTailRegenerationV2 prior/tail strict split.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.excursionLabelShiftStrictMonoV2 (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by sorry
