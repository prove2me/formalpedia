-- Prove2me | Theorems.hex_d1.hex_b8.Thm_QEC_Coding_FiberBundle_RandomBase_columnDistribution_apply
-- name    : QEC.Coding.FiberBundle.RandomBase.columnDistribution_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:28:00.589302+00:00
-- url     : https://prove2.me/theorems/d1b8e420-87dc-4550-9586-3716616f85f6
-- title:
--   Random Base: column Distribution apply
-- statement:
--   The Random Base construction uses the column Distribution apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase/Rank.lean#L57-L65
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase/Rank.lean#L57-L65

import Definitions.hex_85.hex_1d.Def_QEC_Coding_FiberBundle_RandomBase
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_e2.hex_e1.Def_QEC_Coding_FiberBundle_RandomBase_Rank
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.RandomBase
open scoped BigOperators
open MeasureTheory
universe u

theorem QEC.Coding.FiberBundle.RandomBase.columnDistribution_apply
    (r Delta : Nat) (hDelta : Delta ≤ 4 * r)
    (column : ColumnSample r) :
    columnDistribution r Delta hDelta column =
      ∏ a : Fin (3 * r),
        cond (column a)
          (incidenceProbability (4 * r) Delta)
          (1 - incidenceProbability (4 * r) Delta) := by sorry
