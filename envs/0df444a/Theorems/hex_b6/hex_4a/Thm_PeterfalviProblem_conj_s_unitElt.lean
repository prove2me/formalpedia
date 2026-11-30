-- Prove2me | Theorems.hex_b6.hex_4a.Thm_PeterfalviProblem_conj_s_unitElt
-- name    : PeterfalviProblem.conj_s_unitElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:21.495516+00:00
-- url     : https://prove2.me/theorems/b64ae136-826c-4547-ae9f-0b1971272d81
-- title:
--   Peterfalvi Problem: conj s unit Elt
-- statement:
--   Conjugating `x = σ(inl 1)` by `σ(inr u)` gives `σ(inl u⁻¹)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L131-L138
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L131-L138

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.conj_s_unitElt (data : Witness p q G) (u : normOneUnits p q) :
    (unitElt data u)⁻¹ * data.s * unitElt data u =
      fieldHom data (Multiplicative.ofAdd
        (((u⁻¹ : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q)) := by sorry
