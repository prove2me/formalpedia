-- Prove2me | Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
-- name    : PeterfalviProblem.normOneVal_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:15.484717+00:00
-- url     : https://prove2.me/theorems/9b384816-4a64-479a-82a0-edf5ff555bde
-- title:
--   Peterfalvi Problem: norm One Val inv
-- statement:
--   The Peterfalvi Problem construction uses the norm One Val inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L108-L110
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L108-L110

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.normOneVal_inv (u : normOneUnits p q) :
    normOneVal u⁻¹ = (normOneVal u)⁻¹ := by sorry
