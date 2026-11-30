-- Prove2me | Theorems.hex_63.hex_7f.Thm_PeterfalviProblem_conj_smul_map
-- name    : PeterfalviProblem.conj_smul_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:37.523894+00:00
-- url     : https://prove2.me/theorems/637fa256-0205-4386-ad2e-2f8b290d0a32
-- title:
--   Peterfalvi Problem: conj smul map
-- statement:
--   Conjugating the image of a homomorphism is the image of the conjugated homomorphism.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L69-L78
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L69-L78

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.conj_smul_map {H : Type*} [Group H] (g : G) (K : Subgroup H) (f : H →* G) :
    MulAut.conj g • K.map f = K.map ((MulAut.conj g).toMonoidHom.comp f) := by sorry
