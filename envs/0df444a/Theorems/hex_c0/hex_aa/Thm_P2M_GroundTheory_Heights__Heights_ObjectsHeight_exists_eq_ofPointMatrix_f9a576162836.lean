-- Prove2me | Theorems.hex_c0.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_ObjectsHeight_exists_eq_ofPointMatrix_f9a576162836
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsHeight_exists_eq_ofPointMatrix_f9a576162836
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:42:33.445069+00:00
-- url     : https://prove2.me/theorems/c0aa673c-b0e3-4890-aeaa-70fe84b7d94a
-- title:
--   P2 M Ground Theory Heights  Heights Objects Height exists eq of Point Matrix f9a576162836: P2 M Ground Theory Heights  Heights Objects Height exists eq of Point Matrix f9a576162836
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Height exists eq of Point Matrix f9a576162836 construction uses the P2 M Ground Theory Heights  Heights Objects Height exists eq of Point Matrix f9a576162836 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/GaussNormEqCoeffGaussNorm.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/GaussNormEqCoeffGaussNorm.lean#L46-L53

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_34.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_GaussNormEqCoeffGaussNorm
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
open MvPolynomial MeasureTheory NumberField Matrix ProbabilityTheory
noncomputable section
open GroundTheory.Heights₂.Heights.ObjectsHeight
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ObjectsHeight_exists_eq_ofPointMatrix_f9a576162836 (h : HermNorm n) :
    ∃ (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S), h = ofPointMatrix S hS := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsHeight».«exists_eq_ofPointMatrix» := P2M_GroundTheory_Heights__Heights_ObjectsHeight_exists_eq_ofPointMatrix_f9a576162836
