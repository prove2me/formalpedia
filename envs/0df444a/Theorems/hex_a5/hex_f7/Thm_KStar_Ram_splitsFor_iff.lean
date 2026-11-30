-- Prove2me | Theorems.hex_a5.hex_f7.Thm_KStar_Ram_splitsFor_iff
-- name    : KStar.Ram.splitsFor_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:32:56.665448+00:00
-- url     : https://prove2.me/theorems/a5f7dd9e-947c-5572-9267-429d0677f967
-- title:
--   Ram: splits For iff
-- statement:
--   The Ram construction uses the splits For iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Decomp.lean#L74-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Decomp.lean#L74-L109

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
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

theorem KStar.Ram.splitsFor_iff (ψ : DirichletCharacter ℂ N) :
    inertiaUnits N l ≤ decompUnits N l ∧
      (SplitsFor l ψ ↔ ∀ u ∈ decompUnits N l, ψ (u : ZMod N) = 1) := by sorry
