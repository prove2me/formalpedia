-- Prove2me | Theorems.hex_d6.hex_0e.Thm_Kyprianou_Ch06_Bridges_excursionOfRealLtTopV1
-- name    : Kyprianou.Ch06.Bridges.excursionOfRealLtTopV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:34:10.971018+00:00
-- url     : https://prove2.me/theorems/d60e84aa-e089-577c-8914-6bdf4d2f84c4
-- title:
--   ENNReal ofReal is always finite
-- statement:
--   Any ENNReal.ofReal value is finite (< top). Isolates the n Einf < top finiteness needed for the excursion intensity in Theorem 6.15.
-- source:
--   Needed for canonicalExcursionStoppedPoissonLawV2 n Einf < top clause.

import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.excursionOfRealLtTopV1 (q : Real) : ENNReal.ofReal q < Top.top := by sorry
