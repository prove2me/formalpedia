-- Prove2me | Theorems.hex_70.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassEpstein_proof_5a6fd3bcb06f
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassEpstein_proof_5a6fd3bcb06f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:10.356487+00:00
-- url     : https://prove2.me/theorems/704cd71f-c129-5f80-bdd6-53ed46929e36
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Epstein proof 5a6fd3bcb06f: P2 M Ground Theory Heights  Heights Chowla Selberg Class Epstein proof 5a6fd3bcb06f
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Epstein proof 5a6fd3bcb06f construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Epstein proof 5a6fd3bcb06f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L171-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L171-L200

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_4f.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassPeriodInvConj
import Definitions.hex_27.hex_71.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassReducedParamsNonemptyPf
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein
import Theorems.hex_bd.hex_5f.Thm_P2M_GroundTheory_Heights__Theta_ClassReducedParamsNonempty_proof_bc2f76b21936
import Theorems.hex_97.hex_f0.Thm_P2M_GroundTheory_Heights__Theta_DedekindBound_proof_53e4bf3d69ed
import Theorems.hex_5f.hex_bb.Thm_P2M_GroundTheory_Heights__Theta_EtaLogPeriodNegConj_proof_d791d33798ab
import Theorems.hex_4e.hex_b5.Thm_P2M_GroundTheory_Heights__Theta_EtaPeriodLatticeClass_proof_5ed92fbeca18

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassEpstein_proof_5a6fd3bcb06f [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K) :
    ClassEpstein.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassEpstein».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassEpstein_proof_5a6fd3bcb06f
