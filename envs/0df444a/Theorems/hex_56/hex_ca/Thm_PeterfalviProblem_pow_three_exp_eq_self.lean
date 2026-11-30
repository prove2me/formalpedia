-- Prove2me | Theorems.hex_56.hex_ca.Thm_PeterfalviProblem_pow_three_exp_eq_self
-- name    : PeterfalviProblem.pow_three_exp_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:34:28.177699+00:00
-- url     : https://prove2.me/theorems/56ca56ca-aacd-50ce-be28-3e644db2261f
-- title:
--   Peterfalvi Problem: pow three exp eq self
-- statement:
--   If `g w = wᵉ g` for all `w ∈ σ(U)`, then `w^{e³} = w` for all `w ∈ σ(U)`. Indeed
--   conjugating by `g` three times is conjugating by `g³ = 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L70-L91
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L70-L91

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.pow_three_exp_eq_self (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) {z : G} (hz : z ∈ data.U) :
    z ^ (e * e * e) = z := by sorry
