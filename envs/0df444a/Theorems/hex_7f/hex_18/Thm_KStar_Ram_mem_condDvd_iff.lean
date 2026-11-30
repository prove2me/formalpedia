-- Prove2me | Theorems.hex_7f.hex_18.Thm_KStar_Ram_mem_condDvd_iff
-- name    : KStar.Ram.mem_condDvd_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:38.020394+00:00
-- url     : https://prove2.me/theorems/7f1880c5-f12e-574f-b2fa-80ff85d7925f
-- title:
--   Ram: mem cond Dvd iff
-- statement:
--   The Ram construction uses the mem cond Dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDvd.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDvd.lean#L31-L41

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

theorem KStar.Ram.mem_condDvd_iff (m : ℕ) (ψ : DirichletCharacter ℂ N) :
    (ψ ∈ condDvd N m ↔ ψ.conductor ∣ m) ∧ (m ∣ N → Nat.card (condDvd N m) = Nat.totient m) := by sorry
