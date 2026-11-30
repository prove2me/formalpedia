-- Prove2me | Theorems.hex_52.hex_d9.Thm_P2M_GlobalTheory_ZH_RatModel_comp_opens_toSpec__eq_valMap_0f05f184aa8e
-- name    : P2M_GlobalTheory_ZH_RatModel_comp_opens_toSpec__eq_valMap_0f05f184aa8e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:37.639891+00:00
-- url     : https://prove2.me/theorems/52d99dc8-4dcc-57ae-914a-60720b55bd62
-- title:
--   P2 M Global Theory ZH Rat Model comp opens to Spec  eq val Map 0f05f184aa8e: P2 M Global Theory ZH Rat Model comp opens to Spec  eq val Map 0f05f184aa8e
-- statement:
--   The P2 M Global Theory ZH Rat Model comp opens to Spec  eq val Map 0f05f184aa8e construction uses the P2 M Global Theory ZH Rat Model comp opens to Spec  eq val Map 0f05f184aa8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomSpecOfLeRingOn.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomSpecOfLeRingOn.lean#L13-L24

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_be.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomSpecOfLeRingOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points

theorem P2M_GlobalTheory_ZH_RatModel_comp_opens_toSpec__eq_valMap_0f05f184aa8e {C : Type} [CommRing C] {X : Scheme.{0}} (U : X.Opens)
    (eta : Sp C ⟶ U.toScheme) (h : ⊤ ≤ (eta ≫ U.ι) ⁻¹ᵁ U) :
    eta ≫ U.toSpecΓ = Spec.map (valMap (eta ≫ U.ι) U h) := by sorry

alias «GlobalTheory».«ZH».«RatModel».«comp_opens_toSpecΓ_eq_valMap» := P2M_GlobalTheory_ZH_RatModel_comp_opens_toSpec__eq_valMap_0f05f184aa8e
