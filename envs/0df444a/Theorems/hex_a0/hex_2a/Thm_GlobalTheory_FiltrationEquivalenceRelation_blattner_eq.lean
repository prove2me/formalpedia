-- Prove2me | Theorems.hex_a0.hex_2a.Thm_GlobalTheory_FiltrationEquivalenceRelation_blattner_eq
-- name    : GlobalTheory.FiltrationEquivalenceRelation.blattner_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:18.949865+00:00
-- url     : https://prove2.me/theorems/a02a418b-2a04-5db5-bc71-6c14561ebd39
-- title:
--   Filtration Equivalence Relation: blattner eq
-- statement:
--   The Filtration Equivalence Relation construction uses the blattner eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1047-L1052
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1047-L1052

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

theorem GlobalTheory.FiltrationEquivalenceRelation.blattner_eq {lam : Ix p q → ℚ} (hl : IsParam lam) (a : Ix p q) :
    ((blattner lam a : ℚ) : ℝ) = lam a + rN lam a / 2 - rC a / 2 := by sorry
