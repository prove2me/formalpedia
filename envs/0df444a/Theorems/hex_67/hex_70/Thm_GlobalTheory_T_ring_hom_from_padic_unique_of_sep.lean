-- Prove2me | Theorems.hex_67.hex_70.Thm_GlobalTheory_T_ring_hom_from_padic_unique_of_sep
-- name    : GlobalTheory.T.ring_hom_from_padic_unique_of_sep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:09.304693+00:00
-- url     : https://prove2.me/theorems/677021e4-8a96-4035-a1bf-de8b34c45ad8
-- title:
--   T: ring hom from padic unique of sep
-- statement:
--   The T construction uses the ring hom from padic unique of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomFromPadicUniqueOfSepStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomFromPadicUniqueOfSepStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSep
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_1d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ring_hom_from_padic_unique_of_sep : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Ring R], (∀ x : R, (∀ n : ℕ, ∃ y : R, x = (p : R) ^ n * y) → x = 0) → ∀ f g : ℤ_[p] →+* R, f = g := by sorry
