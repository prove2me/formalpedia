-- Prove2me | Theorems.hex_72.hex_0f.Thm_KStar_Ram_card_fieldChars
-- name    : KStar.Ram.card_fieldChars
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:28:54.991865+00:00
-- url     : https://prove2.me/theorems/720f8a09-e803-537d-9170-8718f18489ed
-- title:
--   Ram: card field Chars
-- statement:
--   The Ram construction uses the card field Chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CycInertia.lean#L131-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CycInertia.lean#L131-L175

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
import Definitions.hex_b8.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorLocalPartDvdIff
import Definitions.hex_b4.hex_b9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open NumberField DirichletCharacter IsCyclotomicExtension.Rat
open scoped Pointwise
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem KStar.Ram.card_fieldChars (E : IntermediateField ℚ K) :
    Nat.card (fieldChars N E) = Module.finrank ℚ E ∧
      (IsTotallyReal E ↔ ∀ ψ ∈ fieldChars N E, ψ.Even) := by sorry
