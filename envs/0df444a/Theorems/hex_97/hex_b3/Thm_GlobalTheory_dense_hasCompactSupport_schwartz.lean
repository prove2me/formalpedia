-- Prove2me | Theorems.hex_97.hex_b3.Thm_GlobalTheory_dense_hasCompactSupport_schwartz
-- name    : GlobalTheory.dense_hasCompactSupport_schwartz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:00.489037+00:00
-- url     : https://prove2.me/theorems/97b3ae85-4e5d-4e21-9f2c-09f1d8f15a87
-- title:
--   Global Theory: dense has Compact Support schwartz
-- statement:
--   The Global Theory construction uses the dense has Compact Support schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseCompactSupportSchwartz.lean#L25-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseCompactSupportSchwartz.lean#L25-L74

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_ea.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.dense_hasCompactSupport_schwartz : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V], Dense {φ : SchwartzMap V ℂ | HasCompactSupport (⇑φ)} := by sorry
