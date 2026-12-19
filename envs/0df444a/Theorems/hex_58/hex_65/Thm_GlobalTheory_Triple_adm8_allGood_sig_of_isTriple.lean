-- Prove2me | Theorems.hex_58.hex_65.Thm_GlobalTheory_Triple_adm8_allGood_sig_of_isTriple
-- name    : GlobalTheory.Triple.adm8_allGood_sig_of_isTriple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:07:47.039416+00:00
-- url     : https://prove2.me/theorems/58657e6d-a7b5-5488-9e97-9eb17c7d80a6
-- title:
--   Triple: adm8 all Good sig of is Triple
-- statement:
--   The Triple construction uses the adm8 all Good sig of is Triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SatakeIdentityOfIsTriple.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SatakeIdentityOfIsTriple.lean#L106-L108

import Definitions.hex_1d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfIsOfFinOrderOfCharpoly
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_7a.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsTripleAtOfConj
import Definitions.hex_eb.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SGalRead
import Definitions.hex_80.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AlIsTripleWithcharpolyFrob
import Definitions.hex_19.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GalRead
import Definitions.hex_60.hex_a0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SatakeIdentityOfIsTriple
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_72.hex_26.Thm_GlobalTheory_Triple_IsGaloisTripleOfExpansion_sig_all
import Theorems.hex_b4.hex_cd.Thm_GlobalTheory_Triple_IsTripleOf_sig_all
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
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction.Gen
open Formalism.L2.Host (HChar CharFrame)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE)
open GlobalTheory.TripleGal (UnrRho HkFrob)
variable {D : D7} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {s : X.Sig i}
variable {Y : NExp D.R D.host D.what₂ D.LL0 D.nd X}

theorem GlobalTheory.Triple.adm8_allGood_sig_of_isTriple (D : D7) (h : _root_.GlobalTheory.Triple.IsGaloisTriple D) :
    Formalism.MainNotions.BlochKatoReduction.Gen.adm8 D.ntw D.nexp ∧ GlobalTheory.TwSys.AllGood D.nexp ∧ D.nexp.sig_all := by sorry
