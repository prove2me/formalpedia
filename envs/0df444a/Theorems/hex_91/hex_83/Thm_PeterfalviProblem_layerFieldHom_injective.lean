-- Prove2me | Theorems.hex_91.hex_83.Thm_PeterfalviProblem_layerFieldHom_injective
-- name    : PeterfalviProblem.layerFieldHom_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:18.975472+00:00
-- url     : https://prove2.me/theorems/91838437-966d-4039-a0fd-dad52023ba46
-- title:
--   Peterfalvi Problem: layer Field Hom injective
-- statement:
--   Each layer is injective, because `σ` is injective.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L154-L158
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L154-L158

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.layerFieldHom_injective (data : Witness p q G) (i : ℕ) :
    Function.Injective (layerFieldHom data i) := by sorry
