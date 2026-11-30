-- Prove2me | Theorems.hex_9e.hex_aa.Thm_GlobalTheory_FiltrationEquivalenceRelation_sb_of_not
-- name    : GlobalTheory.FiltrationEquivalenceRelation.sb_of_not
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:35:11.16615+00:00
-- url     : https://prove2.me/theorems/9eaa758f-ec1c-568c-9819-df2c8bd13f3b
-- title:
--   Filtration Equivalence Relation: sb of not
-- statement:
--   The Filtration Equivalence Relation construction uses the sb of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L19-L20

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

theorem GlobalTheory.FiltrationEquivalenceRelation.sb_of_not {a b c : Ix p q} (h : ¬ sameBlock a b) (h' : ¬ sameBlock b c) : sameBlock a c := by sorry
