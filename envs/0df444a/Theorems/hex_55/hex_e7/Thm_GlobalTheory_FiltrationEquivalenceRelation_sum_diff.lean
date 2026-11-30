-- Prove2me | Theorems.hex_55.hex_e7.Thm_GlobalTheory_FiltrationEquivalenceRelation_sum_diff
-- name    : GlobalTheory.FiltrationEquivalenceRelation.sum_diff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:35:08.391793+00:00
-- url     : https://prove2.me/theorems/55e77f6d-35f2-54f9-af2f-d376ded7ebe1
-- title:
--   Filtration Equivalence Relation: sum diff
-- statement:
--   The Filtration Equivalence Relation construction uses the sum diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1011-L1019
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1011-L1019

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

theorem GlobalTheory.FiltrationEquivalenceRelation.sum_diff (P : Ix p q → Ix p q → Prop) [∀ a b, Decidable (P a b)] (ν : Ix p q → ℝ) :
    (∑ a, ∑ b, if P a b then ν a - ν b else 0) =
      ∑ a, ν a * ((∑ b, if P a b then (1 : ℝ) else 0) - ∑ b, if P b a then (1 : ℝ) else 0) := by sorry
