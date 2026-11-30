-- Prove2me | Theorems.hex_c2.hex_6d.Thm_KStar_Ram_HostData_at_two
-- name    : KStar.Ram.HostData.at_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:02:26.495577+00:00
-- url     : https://prove2.me/theorems/c26d4cdb-a981-42a7-a952-b330525d1d17
-- title:
--   Host Data: at two
-- statement:
--   The Host Data construction uses the at two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/HostPrimes.lean#L59-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/HostPrimes.lean#L59-L115

import Definitions.hex_e8.hex_5c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostDegree
import Definitions.hex_94.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Places
import Mathlib
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ResDeg
import Definitions.hex_37.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostPrimes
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

theorem KStar.Ram.HostData.at_two (h : HostData n d q₁ ch ps χ) :
    n ∣ ramIdx 2 (hostChars n ch ps χ) ∧
      (¬ 2 ∣ χ.conductor →
        ramIdx 2 (hostChars n ch ps χ) = n ∧
        resDeg 2 (hostChars n ch ps χ) =
          Nat.lcm 2 (orderOf (χ.primitiveCharacter ((2 : ℕ) : ZMod χ.conductor))) ∧
        numPlaces 2 (hostChars n ch ps χ) *
          Nat.lcm 2 (orderOf (χ.primitiveCharacter ((2 : ℕ) : ZMod χ.conductor))) =
            4 * orderOf χ ∧
        numPlaces 2 (evenPart (hostChars n ch ps χ)) *
          Nat.lcm 2 (orderOf (χ.primitiveCharacter ((2 : ℕ) : ZMod χ.conductor))) =
            2 * orderOf χ) := by sorry
