-- Prove2me | Theorems.hex_87.hex_8a.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_sum_filter__999066944871
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_sum_filter__999066944871
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:09.551139+00:00
-- url     : https://prove2.me/theorems/878ad83e-6481-5c49-9dbe-5649379d7a00
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cap WP sum filter  999066944871: P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cap WP sum filter  9990669448
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cap WP sum filter  999066944871 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cap WP sum filter  999066944871 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L22-L26

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_sum_filter__999066944871 {α M : Type*} [AddCommMonoid M] (l : List α) (p : α → Bool) (φ : α → M) :
    ((l.filter p).map φ).sum = (l.map fun a => if p a then φ a else 0).sum := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«SmoothTransferRegularity».«CapWP».«sum_filter'» := P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_sum_filter__999066944871
