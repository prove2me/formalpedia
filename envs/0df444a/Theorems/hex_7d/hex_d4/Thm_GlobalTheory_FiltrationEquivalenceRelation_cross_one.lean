-- Prove2me | Theorems.hex_7d.hex_d4.Thm_GlobalTheory_FiltrationEquivalenceRelation_cross_one
-- name    : GlobalTheory.FiltrationEquivalenceRelation.cross_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:21.681128+00:00
-- url     : https://prove2.me/theorems/7dd45c6a-6d6e-5ced-8ed6-cd0cc1201b80
-- title:
--   Filtration Equivalence Relation: cross one
-- statement:
--   The Filtration Equivalence Relation construction uses the cross one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L841-L851
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L841-L851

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

theorem GlobalTheory.FiltrationEquivalenceRelation.cross_one (h : Rep E) (hU : KSt E U) [FiniteDimensional ℂ U] (hπ : IsPr π U) {c0 : ℝ}
    (hC : ∀ v ∈ U, CK E v = (c0 : ℂ) • v)
    (hb : ∀ ν, ∀ y ∈ Fil E U 2, Hw E ν y → Ph E π 1 y ≠ 0 → c0 + ((p + q : ℕ) : ℝ) + 2 ≤ casK ν) (y : V) :
    ∑ c, ∑ d, ‖π (Nc E c d y)‖ ^ 2 ≤ ∑ c, ∑ d, ∑ a, ∑ b,
      (⟪Kc E a b (π (Nc E c d y)), π (Nc E c d (Kc E a b y) - Kc E a b (Nc E c d y))⟫_ℂ).re := by sorry
