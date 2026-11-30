-- Prove2me | Theorems.hex_90.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_exists_mem_zeroSet_mulVec_eq_4f161ad796b8
-- name    : P2M_GroundTheory_Heights__Heights_exists_mem_zeroSet_mulVec_eq_4f161ad796b8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:47:17.7078+00:00
-- url     : https://prove2.me/theorems/902a9212-63bb-4efe-846e-f9efc491ece2
-- title:
--   P2 M Ground Theory Heights  Heights exists mem zero Set mul Vec eq 4f161ad796b8: P2 M Ground Theory Heights  Heights exists mem zero Set mul Vec eq 4f161ad796b8
-- statement:
--   The P2 M Ground Theory Heights  Heights exists mem zero Set mul Vec eq 4f161ad796b8 construction uses the P2 M Ground Theory Heights  Heights exists mem zero Set mul Vec eq 4f161ad796b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeFiniteFibreDim.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeFiniteFibreDim.lean#L23-L52

import Mathlib
import Definitions.hex_62.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeFiniteFibreDim
import Definitions.hex_5f.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeFibreDegree
import Definitions.hex_ae.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMassOfFibre
import Definitions.hex_fc.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjectionsContainOpen
import Definitions.hex_78.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeAvoidsFinite
import Definitions.hex_f8.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjHomInjective
import Definitions.hex_b4.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeAvoidsOpen
import Definitions.hex_b0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeAvoidsExists
import Definitions.hex_52.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLeadIdealDim
import Definitions.hex_92.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearFormCut
import Definitions.hex_e6.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHomogDimZeroPow
import Definitions.hex_eb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeFiniteFibreDim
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
open MvPolynomial MeasureTheory
open scoped Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_exists_mem_zeroSet_mulVec_eq_4f161ad796b8 {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {B : Matrix (Fin d) (Fin n) ℂ} (hB : ComplexSets.IsFiniteProjection J B) (x : Fin d → ℂ) :
    ∃ z ∈ ComplexSets.zeroSet J, B *ᵥ z = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«exists_mem_zeroSet_mulVec_eq» := P2M_GroundTheory_Heights__Heights_exists_mem_zeroSet_mulVec_eq_4f161ad796b8
