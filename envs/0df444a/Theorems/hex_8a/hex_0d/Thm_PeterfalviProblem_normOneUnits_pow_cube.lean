-- Prove2me | Theorems.hex_8a.hex_0d.Thm_PeterfalviProblem_normOneUnits_pow_cube
-- name    : PeterfalviProblem.normOneUnits_pow_cube
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:29.931738+00:00
-- url     : https://prove2.me/theorems/8a0d4fd2-1774-4fd0-bb96-c5a2ce241eeb
-- title:
--   Peterfalvi Problem: norm One Units pow cube
-- statement:
--   `u^{e³} = u` for every norm-one unit `u`. This is `pow_three_exp_eq_self`, pulled back
--   along the injective map `σ`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L197-L202
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L197-L202

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.normOneUnits_pow_cube (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (u : normOneUnits p q) : u ^ (e * e * e) = u := by sorry
