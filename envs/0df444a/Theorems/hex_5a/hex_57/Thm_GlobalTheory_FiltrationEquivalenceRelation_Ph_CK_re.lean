-- Prove2me | Theorems.hex_5a.hex_57.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_CK_re
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Ph_CK_re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:25.802885+00:00
-- url     : https://prove2.me/theorems/5a57e82a-067a-58a2-9080-19b60178c9cb
-- title:
--   Filtration Equivalence Relation: Ph CK re
-- statement:
--   The Filtration Equivalence Relation construction uses the Ph CK re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L729-L735
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L729-L735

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Ph_CK_re (h : Rep E) (hU : KSt E U) (hπ : IsPr π U) (k : ℕ) (x : V) :
    (⟪Ph E π k x, Ph E π k (CK E x)⟫_ℂ).re = ∑ w, ∑ a, ∑ b, ‖π (Ew E k w (Kc E a b x))‖ ^ 2 := by sorry
