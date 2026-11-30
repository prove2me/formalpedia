-- Prove2me | Theorems.hex_c6.hex_c4.Thm_GlobalTheory_FiltrationEquivalenceRelation_posC_iff
-- name    : GlobalTheory.FiltrationEquivalenceRelation.posC_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:15:09.106818+00:00
-- url     : https://prove2.me/theorems/c6c4cff6-5692-55ba-b794-03b6397bf8cb
-- title:
--   Filtration Equivalence Relation: pos C iff
-- statement:
--   The Filtration Equivalence Relation construction uses the pos C iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1039-L1045
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1039-L1045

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

theorem GlobalTheory.FiltrationEquivalenceRelation.posC_iff {lam : Ix p q → ℚ} (hl : IsParam lam) {a b : Ix p q} :
    posC a b ↔ sameBlock a b ∧ lam b < lam a := by sorry
