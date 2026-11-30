-- Prove2me | Theorems.hex_61.hex_26.Thm_KStar_IdealValuations_exists_root_congr
-- name    : KStar.IdealValuations.exists_root_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:19.613643+00:00
-- url     : https://prove2.me/theorems/612648ce-998a-5bd7-a8f6-ba1f27c8b25d
-- title:
--   Ideal Valuations: exists root congr
-- statement:
--   The Ideal Valuations construction uses the exists root congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocRootsY.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocRootsY.lean#L146-L148

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
import Theorems.hex_0b.hex_7e.Thm_UpperTheory_Reformulated_B_ExistsRootCongruence_exists_root_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]

theorem KStar.IdealValuations.exists_root_congr {x : PadicAlgCl l} (hx : ‖x‖ = 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl l), ¬ l ∣ m ∧ ζ ^ m = 1 ∧ ‖x - ζ‖ < 1 := by sorry
