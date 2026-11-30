-- Prove2me | Theorems.hex_d4.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_hypotheses_example_44703f3a8899
-- name    : P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_hypotheses_example_44703f3a8899
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:46.262103+00:00
-- url     : https://prove2.me/theorems/d4f216f9-8e67-45d2-b9db-19aa7b28c052
-- title:
--   P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound hypotheses example 44703f3a8899: P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound hypotheses example 44703f3a8899
-- statement:
--   The P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound hypotheses example 44703f3a8899 construction uses the P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound hypotheses example 44703f3a8899 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L183-L189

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

theorem P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_hypotheses_example_44703f3a8899 :
    let c : ℝ := -((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
        ((1 : ℕ) : ℝ) * (2 * Real.log (rootDiscr ℚ) -
          Real.log (rootDiscr (CyclotomicField 4 ℚ))))
    c = -((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
        ((1 : ℕ) : ℝ) * (2 * Real.log (rootDiscr ℚ) -
          Real.log (rootDiscr (CyclotomicField 4 ℚ)))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlatTheorem».«FlatDegreeBound».«hypotheses_example» := P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_hypotheses_example_44703f3a8899
