-- Prove2me | Theorems.hex_b3.hex_36.Thm_GlobalTheory_eq_zero_of_infinitely_p_divisible
-- name    : GlobalTheory.eq_zero_of_infinitely_p_divisible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:10.494669+00:00
-- url     : https://prove2.me/theorems/b336a311-dde5-5a56-ae25-b0c4cfa11bac
-- title:
--   Global Theory: eq zero of infinitely p divisible
-- statement:
--   The Global Theory construction uses the eq zero of infinitely p divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicRingHomUniqueAdicComplete.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicRingHomUniqueAdicComplete.lean#L8-L15

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_1d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSepStatement
import Definitions.hex_7e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.eq_zero_of_infinitely_p_divisible (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (x : O)
    (hx : ∀ n : ℕ, ∃ y : O, x = (p : O) ^ n * y) : x = 0 := by sorry
