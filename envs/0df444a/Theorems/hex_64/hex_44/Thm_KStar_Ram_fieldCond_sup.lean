-- Prove2me | Theorems.hex_64.hex_44.Thm_KStar_Ram_fieldCond_sup
-- name    : KStar.Ram.fieldCond_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:41.752199+00:00
-- url     : https://prove2.me/theorems/64449220-3ab9-578e-8ec0-c605cf7e811b
-- title:
--   Ram: field Cond sup
-- statement:
--   The Ram construction uses the field Cond sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDvd.lean#L71-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDvd.lean#L71-L83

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

theorem KStar.Ram.fieldCond_sup (X Y : Subgroup (DirichletCharacter ℂ N)) (χ : DirichletCharacter ℂ N) :
    fieldCond (X ⊔ Y) = Nat.lcm (fieldCond X) (fieldCond Y) ∧
      fieldCond (Subgroup.zpowers χ) = χ.conductor ∧
      ∀ m, fieldCond X ∣ m ↔ X ≤ condDvd N m := by sorry
