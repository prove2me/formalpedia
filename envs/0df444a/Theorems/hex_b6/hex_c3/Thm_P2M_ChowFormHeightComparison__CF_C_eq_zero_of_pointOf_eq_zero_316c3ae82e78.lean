-- Prove2me | Theorems.hex_b6.hex_c3.Thm_P2M_ChowFormHeightComparison__CF_C_eq_zero_of_pointOf_eq_zero_316c3ae82e78
-- name    : P2M_ChowFormHeightComparison__CF_C_eq_zero_of_pointOf_eq_zero_316c3ae82e78
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:21:29.453072+00:00
-- url     : https://prove2.me/theorems/b6c3fecc-52be-5203-b542-4146e2bd2f9f
-- title:
--   P2 M Chow Form Height Comparison  CF C eq zero of point Of eq zero 316c3ae82e78: P2 M Chow Form Height Comparison  CF C eq zero of point Of eq zero 316c3ae82e78
-- statement:
--   The P2 M Chow Form Height Comparison  CF C eq zero of point Of eq zero 316c3ae82e78 construction uses the P2 M Chow Form Height Comparison  CF C eq zero of point Of eq zero 316c3ae82e78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L14-L21

import Definitions.hex_c8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Assembly
import Definitions.hex_34.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMeetNull
import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {n : ℕ}

theorem P2M_ChowFormHeightComparison__CF_C_eq_zero_of_pointOf_eq_zero_316c3ae82e78 (h : HermNorm n) {y : EuclideanSpace ℂ (Fin n)}
    (hy : h.pointOf y = 0) : y = 0 := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«eq_zero_of_pointOf_eq_zero» := P2M_ChowFormHeightComparison__CF_C_eq_zero_of_pointOf_eq_zero_316c3ae82e78
