-- Prove2me | Theorems.hex_5c.hex_28.Thm_KStar_Ram_fieldCond_evenPart_condDvd_two_pow
-- name    : KStar.Ram.fieldCond_evenPart_condDvd_two_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:39:32.71116+00:00
-- url     : https://prove2.me/theorems/5c283de6-fcbd-5b36-8785-181ad95eaf91
-- title:
--   Ram: field Cond even Part cond Dvd two pow
-- statement:
--   The Ram construction uses the field Cond even Part cond Dvd two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/TwoPower.lean#L42-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/TwoPower.lean#L42-L86

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_d7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_TwoPower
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

theorem KStar.Ram.fieldCond_evenPart_condDvd_two_pow {k : ℕ} (hk : 2 ^ k ∣ N) (h3 : 3 ≤ k) :
    fieldCond (evenPart (condDvd N (2 ^ k))) = 2 ^ k ∧
      ramIdx 2 (evenPart (condDvd N (2 ^ k))) = 2 ^ (k - 2) ∧
      resDeg 2 (evenPart (condDvd N (2 ^ k))) = 1 := by sorry
