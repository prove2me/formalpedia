-- Prove2me | Theorems.hex_73.hex_18.Thm_GlobalTheory_FiltrationEquivalenceRelation_crude
-- name    : GlobalTheory.FiltrationEquivalenceRelation.crude
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:21.544476+00:00
-- url     : https://prove2.me/theorems/731887ea-2446-5095-9ea0-ce8d31879899
-- title:
--   Filtration Equivalence Relation: crude
-- statement:
--   The Filtration Equivalence Relation construction uses the crude property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L411-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L411-L445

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

theorem GlobalTheory.FiltrationEquivalenceRelation.crude (h : Rep E) {ν : Ix p q → ℝ} {y : V} (hy : Hw E ν y) (hy0 : y ≠ 0) {c : ℝ}
    (hc : Cas E y = (c : ℂ) • y) (lam : Ix p q → ℚ) :
    c ≤ casK ν - ∑ a, ∑ b, if ¬ sameBlock a b ∧ lam b < lam a then ν a - ν b else 0 := by sorry
