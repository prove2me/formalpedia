-- Prove2me | Theorems.hex_9b.hex_45.Thm_GlobalTheory_T_ringHom_numberField_dualNumber_snd_eq_zero
-- name    : GlobalTheory.T.ringHom_numberField_dualNumber_snd_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:13.147674+00:00
-- url     : https://prove2.me/theorems/9b45f3ab-5769-4d36-9ffb-ef5b5876c11f
-- title:
--   T: ring Hom number Field dual Number snd eq zero
-- statement:
--   The T construction uses the ring Hom number Field dual Number snd eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomDualNumberSndEqZeroStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomDualNumberSndEqZeroStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomDualNumberSndEqZero
import Mathlib
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomDualNumberSndEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringHom_numberField_dualNumber_snd_eq_zero : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {R : Type} [CommRing R] (φ : F →+* DualNumber R) (a : F), (φ a).snd = 0 := by sorry
