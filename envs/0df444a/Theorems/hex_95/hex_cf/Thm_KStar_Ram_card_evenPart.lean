-- Prove2me | Theorems.hex_95.hex_cf.Thm_KStar_Ram_card_evenPart
-- name    : KStar.Ram.card_evenPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:39.516022+00:00
-- url     : https://prove2.me/theorems/95cff583-e3dc-5fd8-87ad-bb8afbb0463b
-- title:
--   Ram: card even Part
-- statement:
--   The Ram construction uses the card even Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDvd.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDvd.lean#L43-L69

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]

theorem KStar.Ram.card_evenPart (X : Subgroup (DirichletCharacter ℂ N)) :
    (∀ ψ, ψ ∈ evenPart X ↔ ψ ∈ X ∧ ψ.Even) ∧
      ((∃ ψ ∈ X, ψ.Odd) → Nat.card X = 2 * Nat.card (evenPart X)) := by sorry
