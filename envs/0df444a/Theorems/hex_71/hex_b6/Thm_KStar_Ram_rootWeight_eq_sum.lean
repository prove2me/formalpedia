-- Prove2me | Theorems.hex_71.hex_b6.Thm_KStar_Ram_rootWeight_eq_sum
-- name    : KStar.Ram.rootWeight_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:05.721296+00:00
-- url     : https://prove2.me/theorems/71b6d57d-7b65-4179-a34b-3495ad696e0a
-- title:
--   Ram: root Weight eq sum
-- statement:
--   The Ram construction uses the root Weight eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Filtration.lean#L187-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Filtration.lean#L187-L232

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Filtration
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

theorem KStar.Ram.rootWeight_eq_sum (g : (ZMod N)ˣ) (hg : g ≠ 1) :
    rootWeight l (addOrderOf ((g : ZMod N) - 1)) =
      ∑ t ∈ Finset.range (N.factorization l),
        Set.indicator (higherUnits N l t : Set (ZMod N)ˣ)
          (fun _ => 1 / (Nat.card (higherUnits N l t) : ℚ)) g := by sorry
