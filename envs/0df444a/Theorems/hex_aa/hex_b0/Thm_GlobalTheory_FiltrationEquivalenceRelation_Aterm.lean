-- Prove2me | Theorems.hex_aa.hex_b0.Thm_GlobalTheory_FiltrationEquivalenceRelation_Aterm
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Aterm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:08.962942+00:00
-- url     : https://prove2.me/theorems/aab028f6-5367-5c4e-99ed-6b82ae46708f
-- title:
--   Filtration Equivalence Relation: Aterm
-- statement:
--   The Filtration Equivalence Relation construction uses the Aterm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L673-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L673-L711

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Aterm (h : Rep E) (y : V) :
    ∑ c, ∑ d, ∑ a, ∑ b, ‖π (Nc E c d (Kc E a b y) - Kc E a b (Nc E c d y))‖ ^ 2 =
      ((p + q : ℕ) : ℝ) * ∑ c, ∑ d, ‖π (Nc E c d y)‖ ^ 2 := by sorry
