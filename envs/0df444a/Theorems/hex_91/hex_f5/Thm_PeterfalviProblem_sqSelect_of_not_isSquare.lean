-- Prove2me | Theorems.hex_91.hex_f5.Thm_PeterfalviProblem_sqSelect_of_not_isSquare
-- name    : PeterfalviProblem.sqSelect_of_not_isSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:36:14.548994+00:00
-- url     : https://prove2.me/theorems/91f520cd-bd67-5c03-939a-9209a7daa48f
-- title:
--   Peterfalvi Problem: sq Select of not is Square
-- statement:
--   The Peterfalvi Problem construction uses the sq Select of not is Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L203-L204
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L203-L204

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.sqSelect_of_not_isSquare {x lamP lamM : GaloisField p q} (h : ¬IsSquare x) :
    sqSelect x lamP lamM = lamM := by sorry
