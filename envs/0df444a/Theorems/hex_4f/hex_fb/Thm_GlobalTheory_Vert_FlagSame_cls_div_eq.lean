-- Prove2me | Theorems.hex_4f.hex_fb.Thm_GlobalTheory_Vert_FlagSame_cls_div_eq
-- name    : GlobalTheory.Vert.FlagSame.cls_div_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:38:40.805327+00:00
-- url     : https://prove2.me/theorems/4ffbcd54-eeb7-55e7-aeaf-3f1d9353827a
-- title:
--   Flag Same: cls div eq
-- statement:
--   The Flag Same construction uses the cls div eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairSameStepsPointEq.lean#L78-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairSameStepsPointEq.lean#L78-L92

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairSameStepsPointEq
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.FlagSame
open GlobalTheory.Vert.Model

theorem GlobalTheory.Vert.FlagSame.cls_div_eq {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Model O}
    {E E' : B.X.Modules} {φ : B.GenIso E E'} {N : ℕ} (P P' : FlagPair φ N) (i : Fin N)
    (e₀ : P.fl.F i.castSucc ≅ P'.fl.F i.castSucc) (e₁ : P.fl.F i.succ ≅ P'.fl.F i.succ)
    (he₁ : e₁.hom ≫ P'.fl.ι i.succ = P.fl.ι i.succ)
    (w : P.fl.step i ≫ e₁.hom = e₀.hom ≫ P'.fl.step i)
    (e₀' : P.fl'.F i.castSucc ≅ P'.fl'.F i.castSucc) (e₁' : P.fl'.F i.succ ≅ P'.fl'.F i.succ)
    (he₁' : e₁'.hom ≫ P'.fl'.ι i.succ = P.fl'.ι i.succ)
    (w' : P.fl'.step i ≫ e₁'.hom = e₀'.hom ≫ P'.fl'.step i) :
    (P.div i).cls = (P'.div i).cls := by sorry
