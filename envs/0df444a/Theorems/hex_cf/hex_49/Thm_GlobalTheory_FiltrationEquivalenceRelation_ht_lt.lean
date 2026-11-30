-- Prove2me | Theorems.hex_cf.hex_49.Thm_GlobalTheory_FiltrationEquivalenceRelation_ht_lt
-- name    : GlobalTheory.FiltrationEquivalenceRelation.ht_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:35:07.074772+00:00
-- url     : https://prove2.me/theorems/cf490cba-afa7-5e5b-91ce-f04d85c58fd7
-- title:
--   Filtration Equivalence Relation: ht lt
-- statement:
--   The Filtration Equivalence Relation construction uses the ht lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L28-L29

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

theorem GlobalTheory.FiltrationEquivalenceRelation.ht_lt {a b : Ix p q} (h : posC a b) : ht b < ht a := by sorry
