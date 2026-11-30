-- Prove2me | Theorems.hex_72.hex_a6.Thm_KStar_Ram_HostData_card
-- name    : KStar.Ram.HostData.card
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:50:42.074144+00:00
-- url     : https://prove2.me/theorems/72a6b7fc-14a5-45b1-ab99-988bddb1f1bd
-- title:
--   Host Data: card
-- statement:
--   The Host Data construction uses the card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/HostDegree.lean#L119-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/HostDegree.lean#L119-L175

import Definitions.hex_d7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_TwoPower
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
import Definitions.hex_e8.hex_5c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostDegree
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
variable {N : ℕ} [NeZero N] {n d q₁ : ℕ} {ch ps χ : DirichletCharacter ℂ N}

theorem KStar.Ram.HostData.card (h : HostData n d q₁ ch ps χ) :
    ∃ s o : ℕ, Nat.card ↥(evenPart (condDvd N (4 * n)) ⊓ Subgroup.zpowers χ) = 2 ^ s ∧
      s ≤ condExp 2 χ - 2 ∧ orderOf χ = 2 ^ s * o ∧
      Nat.card (hostChars n ch ps χ) = 4 * n * o ∧
      Nat.card (evenPart (hostChars n ch ps χ)) = 2 * n * o ∧
      8 ∣ Nat.card (evenPart (hostChars n ch ps χ)) := by sorry
