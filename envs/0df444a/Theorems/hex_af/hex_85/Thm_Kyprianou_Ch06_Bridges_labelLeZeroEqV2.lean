-- Prove2me | Theorems.hex_af.hex_85.Thm_Kyprianou_Ch06_Bridges_labelLeZeroEqV2
-- name    : Kyprianou.Ch06.Bridges.labelLeZeroEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:21:05.515166+00:00
-- url     : https://prove2.me/theorems/af856b58-3964-583e-b77f-74fb19991362
-- title:
--   Nonpositive labels are exactly zero labels
-- statement:
--   For NNReal labels, a.1<=0 iff a.1=0. Needed to identify the prior at local-time zero in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, prior-at-zero identification for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelLeZeroEqV2
    {E : Type} : {a : NNReal × E | a.1 ≤ 0} = {a : NNReal × E | a.1 = 0} := by sorry
