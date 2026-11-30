-- Prove2me | Theorems.hex_89.hex_ac.Thm_KStar_Ram_conjIn_iff
-- name    : KStar.Ram.conjIn_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:32:58.507564+00:00
-- url     : https://prove2.me/theorems/89ac2192-ae1e-5c13-ac97-51addd58a0c7
-- title:
--   Ram: conj In iff
-- statement:
--   The Ram construction uses the conj In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Decomp.lean#L119-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Decomp.lean#L119-L160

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

theorem KStar.Ram.conjIn_iff (X : Subgroup (DirichletCharacter ℂ N)) :
    (numPlaces l X = 2 * numPlaces l (evenPart X) ↔ ¬ ConjIn X (decompUnits N l)) ∧
      ((∃ ψ ∈ X, ψ.Odd) →
        (ramIdx l X = ramIdx l (evenPart X) ↔ ¬ ConjIn X (inertiaUnits N l))) := by sorry
