-- Prove2me | Theorems.hex_cf.hex_d8.Thm_PeterfalviProblem_layered_relation_of_exp
-- name    : PeterfalviProblem.layered_relation_of_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:58.153998+00:00
-- url     : https://prove2.me/theorems/cfd88129-924a-4959-ac0b-076cb17141d7
-- title:
--   Peterfalvi Problem: layered relation of exp
-- statement:
--   **The relation family in `G`.** Suppose that `g w = wᵉ g` for all `w ∈ σ(U)`. Conjugating
--   `(g x)³ = 1` by `v ∈ σ(U)` and moving the conjugation through the three factors with
--   `conj_layer_of_exp` gives
--
--   `(x^{v^{e²}})^{g²} · (x^{vᵉ})^g · x^v = 1`,
--
--   where `z^h = h⁻¹ z h`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L43-L66
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L43-L66

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.layered_relation_of_exp (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) {v : G} (hv : v ∈ data.U) :
    (conjGen data)⁻¹ * ((conjGen data)⁻¹ * ((v ^ (e * e))⁻¹ * data.s * v ^ (e * e)) *
        conjGen data) * conjGen data *
      (((conjGen data)⁻¹ * ((v ^ e)⁻¹ * data.s * v ^ e) * conjGen data) *
        (v⁻¹ * data.s * v)) = 1 := by sorry
