-- Prove2me | Theorems.hex_a4.hex_f1.Thm_PeterfalviProblem_layerFieldHom_one_conj
-- name    : PeterfalviProblem.layerFieldHom_one_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:34:51.349786+00:00
-- url     : https://prove2.me/theorems/a4f14a4d-94fc-47d2-8fe7-4457b929ffba
-- title:
--   Peterfalvi Problem: layer Field Hom one conj
-- statement:
--   Let `p₀ = p₁ + 1` and `r₀ = r₁ + 1` be two such pairs with `p₀ᵉ - p₁ᵉ = r₀ᵉ - r₁ᵉ`. Write
--   `δ = r₀ᵉ - p₀ᵉ`, `K(p) = p₁^{e²} - p₀^{e²}` and `K(r) = r₁^{e²} - r₀^{e²}`. Comparing the two
--   factorizations of `d(z)` from `layerFieldHom_two_factor` gives
--
--   `b(K(r) z^{e²}) = a(δ zᵉ) · b(K(p) z^{e²}) · a(-δ zᵉ)`.
--
--   So conjugation by an element of the layer `a` maps one element of the layer `b` to another.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L270-L315
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L270-L315

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.layerFieldHom_one_conj (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (p₀ p₁ r₀ r₁ z : normOneUnits p q)
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hcoll : normOneVal p₀ ^ e - normOneVal p₁ ^ e = normOneVal r₀ ^ e - normOneVal r₁ ^ e) :
    layerFieldHom data 1 (Multiplicative.ofAdd
        ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) * normOneVal z ^ (e * e)))
      = layerFieldHom data 0 (Multiplicative.ofAdd
            ((normOneVal r₀ ^ e - normOneVal p₀ ^ e) * normOneVal z ^ e)) *
        layerFieldHom data 1 (Multiplicative.ofAdd
            ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) * normOneVal z ^ (e * e))) *
        layerFieldHom data 0 (Multiplicative.ofAdd
            (-((normOneVal r₀ ^ e - normOneVal p₀ ^ e) * normOneVal z ^ e))) := by sorry
