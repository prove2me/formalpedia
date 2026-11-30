-- Prove2me | Theorems.hex_9b.hex_68.Thm_P2M_GroundTheory_Heights__Heights_unit_one_5dc29d21d523
-- name    : P2M_GroundTheory_Heights__Heights_unit_one_5dc29d21d523
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:01:58.066424+00:00
-- url     : https://prove2.me/theorems/9b68e83a-db94-4803-a6c6-d82029c381c9
-- title:
--   P2 M Ground Theory Heights  Heights unit one 5dc29d21d523: P2 M Ground Theory Heights  Heights unit one 5dc29d21d523
-- statement:
--   The P2 M Ground Theory Heights  Heights unit one 5dc29d21d523 construction uses the P2 M Ground Theory Heights  Heights unit one 5dc29d21d523 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/IsProbabilityMeasureSphereLaw.lean#L297-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/IsProbabilityMeasureSphereLaw.lean#L297-L297

import Mathlib
import Definitions.hex_3f.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LogGaussNormSupportFinite
import Definitions.hex_f0.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HermitianDual
import Definitions.hex_e8.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegree
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_IsProbabilityMeasureSphereLaw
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
open MvPolynomial NumberField MeasureTheory ProbabilityTheory TensorProduct ComplexAt
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_unit_one_5dc29d21d523 : ∑ j, ‖(Pi.single 0 1 : Fin 1 → ℂ) j‖ ^ 2 = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«unit_one» := P2M_GroundTheory_Heights__Heights_unit_one_5dc29d21d523
