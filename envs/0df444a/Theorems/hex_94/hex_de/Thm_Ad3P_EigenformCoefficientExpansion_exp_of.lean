-- Prove2me | Theorems.hex_94.hex_de.Thm_Ad3P_EigenformCoefficientExpansion_exp_of
-- name    : Ad3P.EigenformCoefficientExpansion.exp_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T19:28:26.808191+00:00
-- url     : https://prove2.me/theorems/94de57b7-d899-5cbc-a19b-690f1c670bfc
-- title:
--   Eigenform Coefficient Expansion: exp of
-- statement:
--   The Eigenform Coefficient Expansion construction uses the exp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/CoefZero.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/CoefZero.lean#L10-L19

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_4a.hex_ad.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_CoefZero
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af UpperTheory.V.Sd
open scoped MatrixGroups ModularForm
open Ad3P Ad3P.EigenformCoefficientExpansion

theorem Ad3P.EigenformCoefficientExpansion.exp_of {k N : ℕ} [NeZero N] (f : CuspForm (Gamma1 N) (k : ℤ)) (τ : ℍ) :
    HasSum (fun n : ℕ => coef f n * Complex.exp (2 * Real.pi * Complex.I * n * τ)) (f τ) := by sorry
