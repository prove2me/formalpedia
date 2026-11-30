-- Prove2me | Theorems.hex_7b.hex_92.Thm_PeterfalviProblem_sigmaSL2_apply
-- name    : PeterfalviProblem.sigmaSL2_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:09.119178+00:00
-- url     : https://prove2.me/theorems/7b92ae29-a06f-5136-aacc-d70b990b4b10
-- title:
--   Peterfalvi Problem: sigma SL2 apply
-- statement:
--   The Peterfalvi Problem construction uses the sigma SL2 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L331-L333
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L331-L333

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

theorem PeterfalviProblem.sigmaSL2_apply (hq : q ≠ 0) (g : normOneFrobeniusGroup 2 q) :
    sigmaSL2 q hq g =
      SL2.upper g.left.toAdd * SL2.torus (sqrtHom q (g.right : (GaloisField 2 q)ˣ)) := by sorry
