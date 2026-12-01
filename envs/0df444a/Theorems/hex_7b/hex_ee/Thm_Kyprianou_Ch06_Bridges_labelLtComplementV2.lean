-- Prove2me | Theorems.hex_7b.hex_ee.Thm_Kyprianou_Ch06_Bridges_labelLtComplementV2
-- name    : Kyprianou.Ch06.Bridges.labelLtComplementV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:24:21.326281+00:00
-- url     : https://prove2.me/theorems/7beed137-ac58-5bd0-9903-075195bbaef5
-- title:
--   Strict tail labels complement nonstrict prior labels
-- statement:
--   Tail labels s<a.1 are exactly the complement of prior labels a.1<=s. Needed for prior/tail partition consistency in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, strict-cut complement for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelLtComplementV2
    {E : Type} (s : NNReal) : {a : NNReal × E | s < a.1} = {a : NNReal × E | a.1 ≤ s}ᶜ := by sorry
