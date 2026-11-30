-- Prove2me | Theorems.hex_4c.hex_6e.Thm_PeterfalviProblem_SL2_orderOf_elemY
-- name    : PeterfalviProblem.SL2.orderOf_elemY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:43:15.43227+00:00
-- url     : https://prove2.me/theorems/4c6e8266-0a0f-5136-87df-6f86986c554e
-- title:
--   SL2: order Of elem Y
-- statement:
--   The SL2 construction uses the order Of elem Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L203-L204
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L203-L204

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]

theorem PeterfalviProblem.SL2.orderOf_elemY : orderOf (elemY (F := F)) = 3 := by sorry
