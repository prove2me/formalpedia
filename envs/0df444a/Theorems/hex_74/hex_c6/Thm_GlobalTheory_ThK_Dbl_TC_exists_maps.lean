-- Prove2me | Theorems.hex_74.hex_c6.Thm_GlobalTheory_ThK_Dbl_TC_exists_maps
-- name    : GlobalTheory.ThK.Dbl.TC.exists_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:05.249013+00:00
-- url     : https://prove2.me/theorems/74c618d6-018c-5481-b503-299324e0e9ed
-- title:
--   TC: exists maps
-- statement:
--   The TC construction uses the exists maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConst.lean#L99-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConst.lean#L99-L129

import Definitions.hex_54.hex_88.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstMatch
import Definitions.hex_68.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_8a.hex_11.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKEst (GrpTop EpsOf FinVolU)
open PositivityTheory.ThKF (Unimod)
open PositivityTheory.KCo (SoSt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n' d : ℕ}
open GlobalTheory.ThK.Dbl.TC
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.ThK.Dbl.TC.exists_maps (hD : KDecay) (hF : Factor) (hm : IsMatched B G X om om' R Rf) (s t : ℂ) :
    ∃ (C : Fn F a (a + a') →ₗ[ℂ] (UA σ G.W.J → ℂ)) (C' : Fn F a' (a + a') →ₗ[ℂ] (UA σ G.W.J → ℂ)),
      (∀ y ∈ pairs B G X R Rf, C y.1 = comb G om om' s t y) ∧ ∀ Φ Φ', PolMatch B G X R Rf Φ Φ' → C' Φ' = C Φ := by sorry
