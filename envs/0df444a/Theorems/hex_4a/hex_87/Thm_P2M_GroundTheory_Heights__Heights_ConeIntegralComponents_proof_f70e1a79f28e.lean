-- Prove2me | Theorems.hex_4a.hex_87.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_proof_f70e1a79f28e
-- name    : P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_proof_f70e1a79f28e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:16.179135+00:00
-- url     : https://prove2.me/theorems/4a87d446-216d-5e62-9480-ef2e316b7aaf
-- title:
--   P2 M Ground Theory Heights  Heights Cone Integral Components proof f70e1a79f28e: P2 M Ground Theory Heights  Heights Cone Integral Components proof f70e1a79f28e
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Integral Components proof f70e1a79f28e construction uses the P2 M Ground Theory Heights  Heights Cone Integral Components proof f70e1a79f28e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L96-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L96-L128

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_02.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9
import Theorems.hex_6c.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralPts_proof_2ad87a6c4be5
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_8a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreIdeal_proof_d302268479b9
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_49.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstMemIncIdeal_proof_7bce0fa7429b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open ConeIntegralComponents

theorem P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_proof_f70e1a79f28e (hEx : ChowFormExists.Statement)
    (hBC : ChowFormBaseChange.Statement) (hDim : ConeDimOfChowForm.Statement)
    (hInt : ConeFsLogIntegrable.Statement) (hMeet : ConeMeetNull.Statement) :
    ConeIntegralComponents.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeIntegralComponents».«proof» := P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_proof_f70e1a79f28e
