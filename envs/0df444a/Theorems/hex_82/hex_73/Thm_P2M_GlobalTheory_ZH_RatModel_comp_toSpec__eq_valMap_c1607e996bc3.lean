-- Prove2me | Theorems.hex_82.hex_73.Thm_P2M_GlobalTheory_ZH_RatModel_comp_toSpec__eq_valMap_c1607e996bc3
-- name    : P2M_GlobalTheory_ZH_RatModel_comp_toSpec__eq_valMap_c1607e996bc3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:34.486257+00:00
-- url     : https://prove2.me/theorems/8273c4b0-eec2-576b-bc85-938439cc92a9
-- title:
--   P2 M Global Theory ZH Rat Model comp to Spec  eq val Map c1607e996bc3: P2 M Global Theory ZH Rat Model comp to Spec  eq val Map c1607e996bc3
-- statement:
--   The P2 M Global Theory ZH Rat Model comp to Spec  eq val Map c1607e996bc3 construction uses the P2 M Global Theory ZH Rat Model comp to Spec  eq val Map c1607e996bc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomRangeSubset.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomRangeSubset.lean#L18-L26

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}

theorem P2M_GlobalTheory_ZH_RatModel_comp_toSpec__eq_valMap_c1607e996bc3 {C : Type} [CommRing C] {X : Scheme.{0}} (V : X.Opens) (p : Sp C ⟶ V)
    (h : ⊤ ≤ (p ≫ V.ι) ⁻¹ᵁ V) : p ≫ V.toSpecΓ = Spec.map (valMap (p ≫ V.ι) V h) := by sorry

alias «GlobalTheory».«ZH».«RatModel».«comp_toSpecΓ_eq_valMap» := P2M_GlobalTheory_ZH_RatModel_comp_toSpec__eq_valMap_c1607e996bc3
