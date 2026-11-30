-- Prove2me | Theorems.hex_cf.hex_85.Thm_PeterfalviProblem_SL2_elemW_conj_torus
-- name    : PeterfalviProblem.SL2.elemW_conj_torus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:09.807561+00:00
-- url     : https://prove2.me/theorems/cf857a8c-760d-45f2-9fd0-7d65618de48c
-- title:
--   SL2: elem W conj torus
-- statement:
--   `w [[u, 0], [0, u⁻¹]] w⁻¹ = [[u⁻¹, 0], [0, u]]`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L249-L254
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L249-L254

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

theorem PeterfalviProblem.SL2.elemW_conj_torus (u : Fˣ) :
    elemW * torus u * (elemW (F := F))⁻¹ = torus u⁻¹ := by sorry
