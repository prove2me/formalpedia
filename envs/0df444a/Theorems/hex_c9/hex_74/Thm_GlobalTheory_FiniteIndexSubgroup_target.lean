-- Prove2me | Theorems.hex_c9.hex_74.Thm_GlobalTheory_FiniteIndexSubgroup_target
-- name    : GlobalTheory.FiniteIndexSubgroup.target
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:42:49.543637+00:00
-- url     : https://prove2.me/theorems/c9744c33-430b-4160-ac1c-5829001b1c48
-- title:
--   Finite Index Subgroup: target
-- statement:
--   The Finite Index Subgroup construction uses the target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ImportsTer.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ImportsTer.lean#L47-L49

import Mathlib
import Definitions.hex_3f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FiniteIndexSubgroup
open NumberField

theorem GlobalTheory.FiniteIndexSubgroup.target : ∀ {E : Type} [inst : Field E] [NumberField E] {n : ℕ} (L : Submodule (NumberField.RingOfIntegers E) (Fin n → E)), Submodule.span E (↑L : Set (Fin n → E)) = ⊤ → ∀ (y : Fin n → E), ∃ (ν : NumberField.RingOfIntegers E), ν ≠ (0 : NumberField.RingOfIntegers E) ∧ ν • y ∈ L := by sorry
