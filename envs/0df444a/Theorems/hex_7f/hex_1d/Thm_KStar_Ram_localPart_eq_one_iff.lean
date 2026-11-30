-- Prove2me | Theorems.hex_7f.hex_1d.Thm_KStar_Ram_localPart_eq_one_iff
-- name    : KStar.Ram.localPart_eq_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:43.604839+00:00
-- url     : https://prove2.me/theorems/7f1d77a9-017c-553b-97b1-fdd4800d2c53
-- title:
--   Ram: local Part eq one iff
-- statement:
--   The Ram construction uses the local Part eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ConductorLocalPartDvdIff.lean#L121-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ConductorLocalPartDvdIff.lean#L121-L140

import Definitions.hex_77.hex_a0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LogRootDiscChar
import Definitions.hex_b8.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorLocalPartDvdIff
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
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]

theorem KStar.Ram.localPart_eq_one_iff (ψ : DirichletCharacter ℂ N) :
    (localPart N l ψ = 1 ↔ ∀ u ∈ inertiaUnits N l, ψ (u : ZMod N) = 1) ∧
      (localPart N l ψ = 1 ↔ ¬ l ∣ ψ.conductor) := by sorry
