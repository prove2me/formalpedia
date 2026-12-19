-- Prove2me | Theorems.hex_71.hex_5d.Thm_GlobalTheory_TripleLocal_triple_att_n_of_is_triple_with
-- name    : GlobalTheory.TripleLocal.triple_att_n_of_is_triple_with
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:48:52.018991+00:00
-- url     : https://prove2.me/theorems/715d9793-1b92-5dc1-a7d8-4cebd20aa005
-- title:
--   Triple Local: triple att n of is triple with
-- statement:
--   The Triple Local construction uses the triple att n of is triple with property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TripleAttOfIsTripleWith.lean#L54-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TripleAttOfIsTripleWith.lean#L54-L116

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Triple
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_7a.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsTripleAtOfConj
import Definitions.hex_3d.hex_27.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FrobMatchRho
import Definitions.hex_53.hex_e9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FrobMatchT
import Definitions.hex_22.hex_41.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HkSat
import Definitions.hex_73.hex_37.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TripleAttOfIsTripleWith
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_03.hex_53.Thm_GlobalTheory_Cmp_JumpDict_exists_embOver
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_JumpDictionaryFoundation_embOver_true_apply
import Theorems.hex_c7.hex_9c.Thm_GlobalTheory_JumpDictionaryFoundation_exists_embOver
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.TripleLocal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open Formalism.L2.Host Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.RowTie (WDTie)
open GlobalTheory.HeightCounting (CharSide)
open GlobalTheory.GalOfCusp GlobalTheory.TripleGal GlobalTheory.Triple
open GlobalTheory.TypeLeaf (FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
open GlobalTheory.JumpDictionaryFoundation (exists_embOver embOver_true_apply)
variable {D : D7} {T : WDTie D.nd D.naut} {C₀ C : CharFrame D} (S : CharSide D C₀)
  {art : Ideles D.host.E →* GlobalTheory.HeckeGal.Gab D.host.E D.nd.Om} {i : D.ntw.Tw} {s : D.ntw.Sig i}
  {ρ : Reading D.ntw i (D.ntw.side i s)} {σ : D.what₂.FT} {π : D.naut.CG D.R.r}
  {r : GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting.GalE D →* GL (Fin D.R.r) (Qbar (D.ntw.l i))} {ν : GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting.GalE D →* (D.ntw.O0 i)ˣ}
  {w : D.what₂.places.Pl} {red : GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting.Zbar (D.ntw.l i) →+* FbAt D w}

theorem GlobalTheory.TripleLocal.triple_att_n_of_is_triple_with (hF : FrobDense D) (hG : UpperTheory.GalS.GalHodgeN D T) (ha : GlobalTheory.HeckeGal.IsGlobalArtin art)
    (hχ : IsChars C art ρ) (h : _root_.GlobalTheory.Triple.IsGaloisTripleWithReduction C art ρ s σ π r ν w red) (S : CharSide D C₀) :
    TripleAttN D.naut (bk0 D) i s := by sorry
