-- Prove2me | Theorems.hex_6d.hex_56.Thm_GlobalTheory_FiltrationEquivalenceRelation_dd_eq
-- name    : GlobalTheory.FiltrationEquivalenceRelation.dd_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:37:03.691466+00:00
-- url     : https://prove2.me/theorems/6d56c2e9-41a8-459e-8348-1efc6521a40e
-- title:
--   Filtration Equivalence Relation: dd eq
-- statement:
--   The Filtration Equivalence Relation construction uses the dd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L659-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L659-L665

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

theorem GlobalTheory.FiltrationEquivalenceRelation.dd_eq (h : Rep E) (a b c d : Ix p q) (x : V) :
    Nc E c d (Kc E a b x) - Kc E a b (Nc E c d x) = if sameBlock a b then
      (if d = a then Nc E c b x else 0) - (if b = c then Nc E a d x else 0) else 0 := by sorry
