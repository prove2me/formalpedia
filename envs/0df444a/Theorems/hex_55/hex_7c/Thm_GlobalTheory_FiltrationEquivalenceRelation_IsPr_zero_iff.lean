-- Prove2me | Theorems.hex_55.hex_7c.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_zero_iff
-- name    : GlobalTheory.FiltrationEquivalenceRelation.IsPr.zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:28:17.785571+00:00
-- url     : https://prove2.me/theorems/557cd69e-dc05-493f-8bba-1d3d1f46eac5
-- title:
--   Is Pr: zero iff
-- statement:
--   The Is Pr construction uses the zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L210-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L210-L218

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
variable {E : Ix p q → Ix p q → Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.IsPr.zero_iff {π : Module.End ℂ V} {S : Submodule ℂ V} (h : IsPr π S) {x : V} :
    π x = 0 ↔ x ∈ Sᗮ := by sorry
