-- Prove2me | Theorems.hex_cf.hex_c8.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_inner
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Ph_inner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:02:43.921049+00:00
-- url     : https://prove2.me/theorems/cfc896e1-cec3-434b-a154-3099147061e3
-- title:
--   Filtration Equivalence Relation: Ph inner
-- statement:
--   The Filtration Equivalence Relation construction uses the Ph inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L592-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L592-L594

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Ph_inner (k : ℕ) (x y : V) :
    ⟪Ph E π k x, Ph E π k y⟫_ℂ = ∑ w, ⟪π (Ew E k w x), π (Ew E k w y)⟫_ℂ := by sorry
