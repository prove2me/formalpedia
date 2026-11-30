-- Prove2me | Theorems.hex_9b.hex_b0.Thm_KStar_Ram_avgCondExp_annihilator
-- name    : KStar.Ram.avgCondExp_annihilator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:32:58.516446+00:00
-- url     : https://prove2.me/theorems/9bb0ef8c-4673-55f7-b4f7-d6868dcb456a
-- title:
--   Ram: avg Cond Exp annihilator
-- statement:
--   The Ram construction uses the avg Cond Exp annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Filtration.lean#L145-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Filtration.lean#L145-L185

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

theorem KStar.Ram.avgCondExp_annihilator (H : Subgroup (ZMod N)ˣ) :
    avgCondExp l (annihilator ℂ (H : Set (ZMod N)ˣ)) =
      ∑ t ∈ Finset.range (N.factorization l),
        (1 - (Nat.card ↥(higherUnits N l t ⊓ H) : ℚ) / (Nat.card (higherUnits N l t) : ℚ)) := by sorry
