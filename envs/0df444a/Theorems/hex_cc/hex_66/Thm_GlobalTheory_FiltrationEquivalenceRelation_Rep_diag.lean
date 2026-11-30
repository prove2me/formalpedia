-- Prove2me | Theorems.hex_cc.hex_66.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_diag
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Rep.diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:35:05.865248+00:00
-- url     : https://prove2.me/theorems/cc662ecc-02eb-5a07-a4cc-4d188c99ca73
-- title:
--   Rep: diag
-- statement:
--   The Rep construction uses the diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L176-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L176-L186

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Rep.diag (h : Rep E) (a c d : Ix p q) (x : V) :
    E a a (E c d x) = E c d (E a a x) +
      ((if a = c then (1 : ℂ) else 0) - (if a = d then 1 else 0)) • E c d x := by sorry
