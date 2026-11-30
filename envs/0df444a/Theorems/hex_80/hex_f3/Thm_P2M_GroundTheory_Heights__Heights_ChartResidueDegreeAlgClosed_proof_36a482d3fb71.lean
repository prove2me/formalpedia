-- Prove2me | Theorems.hex_80.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_ChartResidueDegreeAlgClosed_proof_36a482d3fb71
-- name    : P2M_GroundTheory_Heights__Heights_ChartResidueDegreeAlgClosed_proof_36a482d3fb71
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:44.837492+00:00
-- url     : https://prove2.me/theorems/80f32c6f-ce4b-4913-8004-42c91e7fe385
-- title:
--   P2 M Ground Theory Heights  Heights Chart Residue Degree Alg Closed proof 36a482d3fb71: P2 M Ground Theory Heights  Heights Chart Residue Degree Alg Closed proof 36a482d3fb71
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Residue Degree Alg Closed proof 36a482d3fb71 construction uses the P2 M Ground Theory Heights  Heights Chart Residue Degree Alg Closed proof 36a482d3fb71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChartResidueDegreeAlgClosed.lean#L15-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChartResidueDegreeAlgClosed.lean#L15-L244

import Mathlib
import Definitions.hex_24.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartResidueDegreeAlgClosed
import Definitions.hex_50.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowFormBirationalAlgClosed
import Definitions.hex_cc.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartResidueDegree
import Definitions.hex_71.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartResidueDegreeAlgClosed
import Theorems.hex_b3.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_ChartResidueDegree_proof_ed6ab4371d6d
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open ChartResidueDegree

theorem P2M_GroundTheory_Heights__Heights_ChartResidueDegreeAlgClosed_proof_36a482d3fb71 (h₁ : ChowFormBirationalAlgClosed.Statement) (h₂ : ChartFinite.Statement)
    (h₃ : ChartKernel.Statement) (h₄ : ConeDimOfChowForm.Statement) (h₅ : ConeDimComponent.Statement)
    (h₆ : ChowFormExists.Statement) (h₇ : IncidenceGeneric.Statement) (h₈ : ChartLocalOrder.Statement) :
    ChartResidueDegreeAlgClosed.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartResidueDegreeAlgClosed».«proof» := P2M_GroundTheory_Heights__Heights_ChartResidueDegreeAlgClosed_proof_36a482d3fb71
