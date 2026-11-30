-- Prove2me | Theorems.hex_86.hex_fd.Thm_GlobalTheory_FiltrationEquivalenceRelation_main_inner
-- name    : GlobalTheory.FiltrationEquivalenceRelation.main_inner
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:07.145136+00:00
-- url     : https://prove2.me/theorems/86fd3d36-3143-5b1d-a22d-aa306a685203
-- title:
--   Filtration Equivalence Relation: main inner
-- statement:
--   The Filtration Equivalence Relation construction uses the main inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1179-L1282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1179-L1282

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

theorem GlobalTheory.FiltrationEquivalenceRelation.main_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (hlie : IsLieAct act)
    (hadj : ∀ Z x y, ⟪act Z x, y⟫_ℂ = ⟪x, act (adjZ Z) y⟫_ℂ) {lam : Ix p q → ℚ} (hl : IsParam lam)
    (g1 : GapGt lam (((p + q : ℕ) : ℝ) ^ 3 / 24 + 1)) (g2 : GapGt lam (((p + q : ℕ) : ℝ) - 1)) (u : V)
    (hfin : ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ u ∈ W ∧ KStable act W)
    (hu : u ∈ hwSub act (blattner lam))
    (hcas : casimir act u = ((normSq lam - rhoSq (p + q) : ℚ) : ℂ) • u) :
    (∀ Q ≤ GlobalTheory.FockAlg.genSub act {u}, (∀ Z, ∀ y ∈ Q, act Z y ∈ Q) → u ∉ Q → Q = ⊥) ∧
    ∀ μ : Ix p q → ℚ, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
      ∀ x ∈ GlobalTheory.FockAlg.genSub act {u}, x ∈ hwSub act μ → x ∈ S := by sorry
