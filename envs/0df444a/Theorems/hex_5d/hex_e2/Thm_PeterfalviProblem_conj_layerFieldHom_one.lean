-- Prove2me | Theorems.hex_5d.hex_e2.Thm_PeterfalviProblem_conj_layerFieldHom_one
-- name    : PeterfalviProblem.conj_layerFieldHom_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:48.435919+00:00
-- url     : https://prove2.me/theorems/5de28de3-d577-475f-9afa-16374642e960
-- title:
--   Peterfalvi Problem: conj layer Field Hom one
-- statement:
--   Conjugation by `g²` sends the layer `b` to the layer `a`, because `g³ = 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L54-L63
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L54-L63

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.conj_layerFieldHom_one (data : Witness p q G) (hp : p = 3)
    (t : Multiplicative (GaloisField p q)) :
    (conjGen data ^ 2)⁻¹ * layerFieldHom data 1 t * conjGen data ^ 2
      = layerFieldHom data 0 t := by sorry
