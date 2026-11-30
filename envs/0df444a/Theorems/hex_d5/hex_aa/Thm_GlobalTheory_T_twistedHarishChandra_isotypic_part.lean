-- Prove2me | Theorems.hex_d5.hex_aa.Thm_GlobalTheory_T_twistedHarishChandra_isotypic_part
-- name    : GlobalTheory.T.twistedHarishChandra_isotypic_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:25:29.398457+00:00
-- url     : https://prove2.me/theorems/d5aa4c68-4d77-59c2-8951-7ff87d3f47bf
-- title:
--   T: twisted Harish Chandra isotypic part
-- statement:
--   The T construction uses the twisted Harish Chandra isotypic part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHarishChandraIsotypicPartStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHarishChandraIsotypicPartStatement.lean#L7-L8

import Mathlib
import Definitions.hex_79.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPart
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedHarishChandra_isotypic_part : ∀ (F : Type) [Field F] [Finite F], ∀ (t : F →+* F) (a b n : ℕ), n = a + b → ∀ (α A : GL (Fin a) F → ℂ) (β B : GL (Fin b) F → ℂ), IsChar ℂ ℂ A → IsChar ℂ ℂ B → Kills α A → Kills β B → Kills (hcTw t a b α β n) (hc a b A B n) := by sorry
