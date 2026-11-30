-- Prove2me | Theorems.hex_af.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_at_example_57b23e2d985d
-- name    : P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_at_example_57b23e2d985d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:25.788719+00:00
-- url     : https://prove2.me/theorems/afec9b03-7493-490d-85b9-e081e4fd6015
-- title:
--   P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound at example 57b23e2d985d: P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound at example 57b23e2d985d
-- statement:
--   The P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound at example 57b23e2d985d construction uses the P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound at example 57b23e2d985d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L191-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L191-L197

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

theorem P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_at_example_57b23e2d985d (h : FlatDegreeBound.Statement) :
    |-((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
        ((1 : ℕ) : ℝ) * (2 * Real.log (rootDiscr ℚ) -
          Real.log (rootDiscr (CyclotomicField 4 ℚ)))) +
        (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1| ≤
      ((1 : ℕ) : ℝ) * Real.log (rootDiscr (CyclotomicField 4 ℚ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlatTheorem».«FlatDegreeBound».«at_example» := P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_at_example_57b23e2d985d
