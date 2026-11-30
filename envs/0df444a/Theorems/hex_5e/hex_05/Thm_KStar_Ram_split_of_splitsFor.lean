-- Prove2me | Theorems.hex_5e.hex_05.Thm_KStar_Ram_split_of_splitsFor
-- name    : KStar.Ram.split_of_splitsFor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:56.000431+00:00
-- url     : https://prove2.me/theorems/5e05af96-26f8-5a86-8aba-5d21fb808b43
-- title:
--   Ram: split of splits For
-- statement:
--   The Ram construction uses the split of splits For property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Places.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Places.lean#L37-L48

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_94.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Places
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

theorem KStar.Ram.split_of_splitsFor (X : Subgroup (DirichletCharacter ℂ N)) {ch : DirichletCharacter ℂ N}
    (hch : ch ∈ X) (hodd : ch.Odd) (hs : SplitsFor l ch) :
    decompUnits N l ⊔ charKer X ≤ (MulChar.toUnitHom ch).ker ∧ ¬ ConjIn X (decompUnits N l) ∧
      numPlaces l X = 2 * numPlaces l (evenPart X) ∧
      ∀ σ τ : (ZMod N)ˣ, σ⁻¹ * τ ∈ decompUnits N l ⊔ charKer X →
        ch (σ : ZMod N) = ch (τ : ZMod N) := by sorry
