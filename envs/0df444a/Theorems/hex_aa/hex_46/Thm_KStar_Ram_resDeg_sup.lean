-- Prove2me | Theorems.hex_aa.hex_46.Thm_KStar_Ram_resDeg_sup
-- name    : KStar.Ram.resDeg_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:41:14.072977+00:00
-- url     : https://prove2.me/theorems/aa460e0b-946d-44ef-9d9d-0a6625cdb51a
-- title:
--   Ram: res Deg sup
-- statement:
--   The Ram construction uses the res Deg sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ResDeg.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ResDeg.lean#L72-L94

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ResDeg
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

theorem KStar.Ram.resDeg_sup (X Y : Subgroup (DirichletCharacter ℂ N)) (hX : ∀ ψ ∈ X, ¬ l ∣ ψ.conductor) :
    resDeg l (X ⊔ Y) = Nat.lcm (resDeg l X) (resDeg l Y) ∧ ramIdx l (X ⊔ Y) = ramIdx l Y ∧
      vd l (X ⊔ Y) = vd l Y := by sorry
