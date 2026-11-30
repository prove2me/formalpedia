-- Prove2me | Theorems.hex_a6.hex_86.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:02:57.363272+00:00
-- url     : https://prove2.me/theorems/a686c684-a23b-4674-b182-ecc9b197fabb
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETrunc Tail proof c044bae51908: P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETrunc Tail proof c044bae51908
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETrunc Tail proof c044bae51908 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETrunc Tail proof c044bae51908 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncTail.lean#L33-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncTail.lean#L33-L144

import Mathlib
import Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_09.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Definitions.hex_43.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncTail
import Theorems.hex_dd.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_proof_a673b9071a38
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_fc.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailLog_proof_94fe24983c2c
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_03.hex_3a.Thm_ReciprocityTheory_AnForm_M_mIntegrableMul
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_79.hex_3d.Thm_ReciprocityTheory_AnForm_M_st_mInt_zero
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh MIntegrable mInt logNormSec
  mIntLinear mIntNonneg maMeasure_thm mIntCongrNull mIntegrableCont mIntegrableMul
  isPotentialAdd isPotential_ofFun st_smooth_continuous st_mInt_zero)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908 (h₁ : LemmaEScale.Statement) (h₂ : LemmaEEnergy.Statement)
    (h₃ : LemmaEWeight.Statement) (h₄ : LogNormSecIntegrable.Statement) :
    LemmaETruncTail.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«LemmaETruncTail».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908
