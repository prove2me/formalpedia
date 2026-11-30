-- Prove2me | Theorems.hex_96.hex_f0.Thm_GlobalTheory_FiltrationEquivalenceRelation_orth_of_word
-- name    : GlobalTheory.FiltrationEquivalenceRelation.orth_of_word
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:15:07.986403+00:00
-- url     : https://prove2.me/theorems/96f02668-a850-51a4-8073-96c35db9a93e
-- title:
--   Filtration Equivalence Relation: orth of word
-- statement:
--   The Filtration Equivalence Relation construction uses the orth of word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L546-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L546-L551

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.orth_of_word (h : Rep E) (hπ : IsPr π U) : ∀ (k : ℕ) (x : V),
    x ∈ (Fil E U k)ᗮ → (∀ w, π (Ew E k w x) = 0) → x ∈ (Fil E U (k + 1))ᗮ
  := by sorry
