-- Prove2me | Theorems.hex_98.hex_db.Thm_GlobalTheory_T_frameCoeffRing_prime_not_isUnit
-- name    : GlobalTheory.T.frameCoeffRing_prime_not_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:09:08.829279+00:00
-- url     : https://prove2.me/theorems/98db9d87-9aa8-52d6-9e78-9cb295dc2fc0
-- title:
--   T: frame Coeff Ring prime not is Unit
-- statement:
--   The T construction uses the frame Coeff Ring prime not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoeffRingPrimeNotIsUnitStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoeffRingPrimeNotIsUnitStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoeffRingPrimeNotIsUnit
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_29.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoeffRingPrimeNotIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frameCoeffRing_prime_not_isUnit : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (N : ℕ) (F : Frame l ι N), F.Ok → ¬ IsUnit ((l : ℕ) : F.O) := by sorry
