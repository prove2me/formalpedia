-- Prove2me | Theorems.hex_5e.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_hypotheses_example_2156e605e0ff
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_hypotheses_example_2156e605e0ff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T07:51:44.442373+00:00
-- url     : https://prove2.me/theorems/5e4d20ce-cdf6-5464-b779-be068789e127
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers Hilb Irrelevant Zero hypotheses example 2156e605e0ff: P2 M Ground Theory Heights  Heights Field Numbers Hilb Irrelevant Zero hypotheses example 2156e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers Hilb Irrelevant Zero hypotheses example 2156e605e0ff construction uses the P2 M Ground Theory Heights  Heights Field Numbers Hilb Irrelevant Zero hypotheses example 2156e605e0ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/StatementsDegreeBound.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/StatementsDegreeBound.lean#L42-L46

import Mathlib
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_ab.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegreeBound
import Theorems.hex_58.hex_45.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_hypotheses_example_4051c0ae0704
import Theorems.hex_55.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_hypotheses_example_aa81192740bc
import Theorems.hex_8e.hex_83.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_hypotheses_example_0ca615a70965
import Theorems.hex_cd.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_hypotheses_example_499b36c3f9ca
import Theorems.hex_92.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_hypotheses_example_41a071ddf012
import Theorems.hex_13.hex_01.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_hypotheses_example_77f0c5696e4b
import Theorems.hex_c1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_hypotheses_example_79ecb2ebf4ba
import Theorems.hex_4f.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_hypotheses_example_652314d4875e
import Theorems.hex_e6.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_hypotheses_example_ad7ad2c3722d
import Theorems.hex_40.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_hypotheses_example_bd159c78b846
import Theorems.hex_0d.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_hypotheses_example_9fbe5bc3ae39
import Theorems.hex_48.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_hypotheses_example_2d68edfc775d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_hypotheses_example_2156e605e0ff :
    ¬ IsRelevant (Ideal.span (Set.range X) : Ideal (MRing (ProjIdx 1) ℚ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«HilbIrrelevantZero».«hypotheses_example» := P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_hypotheses_example_2156e605e0ff
