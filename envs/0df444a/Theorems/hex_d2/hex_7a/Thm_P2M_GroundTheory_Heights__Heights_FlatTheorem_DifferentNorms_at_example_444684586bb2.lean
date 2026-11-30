-- Prove2me | Theorems.hex_d2.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_at_example_444684586bb2
-- name    : P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_at_example_444684586bb2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:27.992148+00:00
-- url     : https://prove2.me/theorems/d27aff32-fe35-4341-a69b-cd7501d51bc8
-- title:
--   P2 M Ground Theory Heights  Heights Flat Theorem Different Norms at example 444684586bb2: P2 M Ground Theory Heights  Heights Flat Theorem Different Norms at example 444684586bb2
-- statement:
--   The P2 M Ground Theory Heights  Heights Flat Theorem Different Norms at example 444684586bb2 construction uses the P2 M Ground Theory Heights  Heights Flat Theorem Different Norms at example 444684586bb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L177-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L177-L181

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField

theorem P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_at_example_444684586bb2 (h : DifferentNorms.Statement) :
    (Ideal.absNorm (differentIdeal (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) : ℝ) ^
        ((Module.finrank ℚ (CyclotomicField 4 ℚ) : ℝ)⁻¹) =
      rootDiscr (CyclotomicField 4 ℚ) / rootDiscr ℚ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlatTheorem».«DifferentNorms».«at_example» := P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_at_example_444684586bb2
