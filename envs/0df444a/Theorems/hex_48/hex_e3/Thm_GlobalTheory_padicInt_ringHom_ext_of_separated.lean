-- Prove2me | Theorems.hex_48.hex_e3.Thm_GlobalTheory_padicInt_ringHom_ext_of_separated
-- name    : GlobalTheory.padicInt_ringHom_ext_of_separated
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:17.410725+00:00
-- url     : https://prove2.me/theorems/48e3b2a0-3d01-4f8f-aeff-50f3357b020b
-- title:
--   Global Theory: padic Int ring Hom ext of separated
-- statement:
--   The Global Theory construction uses the padic Int ring Hom ext of separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomFromPadicUniqueOfSep.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomFromPadicUniqueOfSep.lean#L7-L26

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_f2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSep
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

theorem GlobalTheory.padicInt_ringHom_ext_of_separated (p : ℕ) [Fact p.Prime] (R : Type) [Ring R]
    (hsep : ∀ x : R, (∀ n : ℕ, ∃ y : R, x = (p : R) ^ n * y) → x = 0) :
    ∀ f g : ℤ_[p] →+* R, f = g := by sorry
