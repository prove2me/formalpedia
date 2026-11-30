-- Prove2me | Theorems.hex_bf.hex_1e.Thm_PeterfalviProblem_SL2_elemY_pow_three
-- name    : PeterfalviProblem.SL2.elemY_pow_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:30.588026+00:00
-- url     : https://prove2.me/theorems/bf1e30ef-f46b-4988-8fb4-1a5ec9f44884
-- title:
--   SL2: elem Y pow three
-- statement:
--   `y³ = 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L189-L193
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L189-L193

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

theorem PeterfalviProblem.SL2.elemY_pow_three : (elemY (F := F)) ^ 3 = 1 := by sorry
