-- Prove2me | Theorems.hex_d2.hex_10.Thm_PeterfalviProblem_sigmaSL2_injective
-- name    : PeterfalviProblem.sigmaSL2_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:13.316096+00:00
-- url     : https://prove2.me/theorems/d21076bd-0bc0-5c0d-9166-d51aad61265d
-- title:
--   Peterfalvi Problem: sigma SL2 injective
-- statement:
--   The Peterfalvi Problem construction uses the sigma SL2 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L335-L348
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L335-L348

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)

theorem PeterfalviProblem.sigmaSL2_injective (hq : q ≠ 0) : Function.Injective (sigmaSL2 q hq) := by sorry
