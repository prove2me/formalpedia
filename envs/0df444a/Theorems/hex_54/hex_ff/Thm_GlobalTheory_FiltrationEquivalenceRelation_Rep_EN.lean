-- Prove2me | Theorems.hex_54.hex_ff.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_EN
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Rep.EN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:17:45.079217+00:00
-- url     : https://prove2.me/theorems/54ff87be-1074-416b-a275-28dba02717e4
-- title:
--   Rep: EN
-- statement:
--   The Rep construction uses the EN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L334-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L334-L357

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Rep.EN (h : Rep E) {a b : Ix p q} (hab : sameBlock a b) (c d : Ix p q) (x : V) :
    E a b (Nc E c d x) = Nc E c d (E a b x) +
      ((if b = c then Nc E a d x else 0) - (if d = a then Nc E c b x else 0)) := by sorry
