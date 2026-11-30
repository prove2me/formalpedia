-- Prove2me | Theorems.hex_a6.hex_77.Thm_PeterfalviProblem_layerFieldHom_two_eq
-- name    : PeterfalviProblem.layerFieldHom_two_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:06.27423+00:00
-- url     : https://prove2.me/theorems/a67720a6-1efb-5f8a-b355-8dbb55e9ef57
-- title:
--   Peterfalvi Problem: layer Field Hom two eq
-- statement:
--   For every norm-one `r`, `d(r) = a(-rᵉ) · b(-r^{e²})`. Apply the relation family to `rᵉ`
--   and use `r^{e³} = r`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L206-L223
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L206-L223

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.layerFieldHom_two_eq (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (r : normOneUnits p q) :
    layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal r))
      = (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (r ^ e))))⁻¹ *
        (layerFieldHom data 1 (Multiplicative.ofAdd (normOneVal (r ^ (e * e)))))⁻¹ := by sorry
