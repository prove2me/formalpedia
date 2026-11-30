-- Prove2me | Theorems.hex_98.hex_ba.Thm_GlobalTheory_LBLift_IsoRel_map_res_val
-- name    : GlobalTheory.LBLift.IsoRel.map_res_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:11:17.884861+00:00
-- url     : https://prove2.me/theorems/98bad65f-ff0a-5533-ab2a-00b5d18c2d36
-- title:
--   Iso Rel: map res val
-- statement:
--   The Iso Rel construction uses the map res val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicativeRelationOfPullbackIsoThickening.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicativeRelationOfPullbackIsoThickening.lean#L78-L83

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_74.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeRelationOfPullbackIsoThickening
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBLift GlobalTheory.LBLift.IsoRel
variable {X X₀ Y Y₀ : Scheme.{0}}

theorem GlobalTheory.LBLift.IsoRel.map_res_val {U V V' : X.Opens} (h : V ≤ U) (h' : V' ≤ V) (a : Γ(X, U)ˣ) :
    (X.presheaf.map (homOfLE h').op).hom (res h a).val = (res (h'.trans h) a).val := by sorry
