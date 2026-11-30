-- Prove2me | Theorems.hex_ca.hex_02.Thm_PeterfalviProblem_unitElt_pow
-- name    : PeterfalviProblem.unitElt_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:31.413014+00:00
-- url     : https://prove2.me/theorems/ca0206fe-49a0-4a0b-9080-2130158de4b7
-- title:
--   Peterfalvi Problem: unit Elt pow
-- statement:
--   The Peterfalvi Problem construction uses the unit Elt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L126-L128
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L126-L128

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.unitElt_pow (data : Witness p q G) (u : normOneUnits p q) (k : ℕ) :
    unitElt data u ^ k = unitElt data (u ^ k) := by sorry
