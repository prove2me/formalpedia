-- Prove2me | Theorems.hex_a8.hex_e5.Thm_GlobalTheory_Shin_HcIso_kills_hcTw
-- name    : GlobalTheory.Shin.HcIso.kills_hcTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:30:43.838742+00:00
-- url     : https://prove2.me/theorems/a8e568f4-accb-4012-8b0d-edf022205abf
-- title:
--   Hc Iso: kills hc Tw
-- statement:
--   The Hc Iso construction uses the kills hc Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHarishChandraIsotypicPart.lean#L13-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHarishChandraIsotypicPart.lean#L13-L56

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartTwistedInductionStatement
import Definitions.hex_61.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotypicPartExteriorProductInflatedSurjectionStatement
import Definitions.hex_79.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPart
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
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcIso

theorem GlobalTheory.Shin.HcIso.kills_hcTw : ∀ (F : Type) [Field F] [Finite F], ∀ (t : F →+* F) (a b n : ℕ), n = a + b →
    ∀ (α A : GL (Fin a) F → ℂ) (β B : GL (Fin b) F → ℂ), IsChar ℂ ℂ A → IsChar ℂ ℂ B → Kills α A →
      Kills β B → Kills (hcTw t a b α β n) (hc a b A B n) := by sorry
