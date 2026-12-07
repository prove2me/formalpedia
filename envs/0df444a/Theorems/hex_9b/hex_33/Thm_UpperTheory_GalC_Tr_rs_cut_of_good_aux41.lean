-- Prove2me | Theorems.hex_9b.hex_33.Thm_UpperTheory_GalC_Tr_rs_cut_of_good_aux41
-- name    : UpperTheory.GalC.Tr.rs_cut_of_good_aux41
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:52:56.74798+00:00
-- url     : https://prove2.me/theorems/9b331d9f-9dd9-5c1d-a02b-e08aa8ff9b32
-- title:
--   Tr: rs cut of good aux41
-- statement:
--   The Tr construction uses the rs cut of good aux41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AdmissibleSevenRestrict.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AdmissibleSevenRestrict.lean#L25-L28

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_18.hex_c0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NoG4Restrict
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_b4.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GaloisAdmissibleOfRestrictedCmDatum
import Definitions.hex_44.hex_af.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleSevenRestrict
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_NRows_Parts_h41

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
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}

theorem UpperTheory.GalC.Tr.rs_cut_of_good_aux41 (hc : c.Good) (h41 : _root_.Formalism.MainNotions.SumRepresentations.provisionFortyOne D) (h : _root_.GlobalTheory.NRows.PointConditions' D) : _root_.GlobalTheory.NRows.PointConditions' (cut D c) := by sorry
