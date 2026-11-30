-- Prove2me | Theorems.hex_78.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_GenericPrimitive_hypotheses_inhabited_71e2713aaa22
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_GenericPrimitive_hypotheses_inhabited_71e2713aaa22
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:01:19.202083+00:00
-- url     : https://prove2.me/theorems/7888809f-f3fb-47f6-9c06-048358cd3a01
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets Generic Primitive hypotheses inhabited 71e2713aaa22: P2 M Ground Theory Heights  Heights Complex Sets Generic Primitive hypotheses inhabited 71e2713aaa
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets Generic Primitive hypotheses inhabited 71e2713aaa22 construction uses the P2 M Ground Theory Heights  Heights Complex Sets Generic Primitive hypotheses inhabited 71e2713aaa22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StGenericPrimitive.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StGenericPrimitive.lean#L25-L30

import Mathlib
import Definitions.hex_2a.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGenericPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_GenericPrimitive_hypotheses_inhabited_71e2713aaa22 :
    IsScalarTower ℚ ℝ ℂ ∧ FiniteDimensional ℝ ℂ ∧ Algebra.IsSeparable ℝ ℂ ∧
      IntermediateField.adjoin ℝ (Set.range ![Complex.I]) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«GenericPrimitive».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_ComplexSets_GenericPrimitive_hypotheses_inhabited_71e2713aaa22
