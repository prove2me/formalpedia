-- Prove2me | Theorems.hex_9d.hex_1b.Thm_Kyprianou_Ch06_Bridges_excursionLabelShiftMonoV1
-- name    : Kyprianou.Ch06.Bridges.excursionLabelShiftMonoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:34:11.094668+00:00
-- url     : https://prove2.me/theorems/9d1b8364-91ac-5625-a592-c70514ad54d4
-- title:
--   NNReal label order embeds monotonically into WithTop
-- statement:
--   Monotone embedding of NNReal labels into WithTop. Isolates the prior-set inclusion {a | a.1 <= s} for the strict-tail regeneration in Theorem 6.15.
-- source:
--   Needed for canonicalExcursionStrictTailRegenerationV2 prior monotonicity.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.excursionLabelShiftMonoV1 (s t : NNReal) (h : s ≤ t) : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by sorry
