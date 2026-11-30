-- Prove2me | Theorems.hex_ae.hex_28.Thm_GlobalTheory_T_dense_schwartz_multiple_nonvanishing
-- name    : GlobalTheory.T.dense_schwartz_multiple_nonvanishing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:39.333117+00:00
-- url     : https://prove2.me/theorems/ae288619-c554-4253-b9b4-a7de4514800c
-- title:
--   T: dense schwartz multiple nonvanishing
-- statement:
--   The T construction uses the dense schwartz multiple nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseSchwartzMultipleNonvanishingStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseSchwartzMultipleNonvanishingStatement.lean#L6-L9

import Mathlib
import Definitions.hex_67.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSchwartzMultipleNonvanishing
import Mathlib
import Definitions.hex_4e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSchwartzMultipleNonvanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dense_schwartz_multiple_nonvanishing : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (g : SchwartzMap V ℂ), (∀ x, g x ≠ 0) → Dense {φ : SchwartzMap V ℂ | HasCompactSupport (⇑φ)} →
    Dense {F : SchwartzMap V ℂ | ∃ ψ : SchwartzMap V ℂ, ∀ x, F x = ψ x * g x} := by sorry
