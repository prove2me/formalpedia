-- Prove2me | Theorems.hex_cf.hex_d3.Thm_GlobalTheory_FiltrationEquivalenceRelation_main
-- name    : GlobalTheory.FiltrationEquivalenceRelation.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:07.649748+00:00
-- url     : https://prove2.me/theorems/cfd3c371-1687-5799-ac46-53be1ddce616
-- title:
--   Filtration Equivalence Relation: main
-- statement:
--   The Filtration Equivalence Relation construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1286-L1304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1286-L1304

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

theorem GlobalTheory.FiltrationEquivalenceRelation.main : ∀ {p q : ℕ} {V : Type} [inst : AddCommGroup V] [inst_1 : Module ℂ V] (act : Formalism.BasicNotions.TH.Mat p q →ₗ[ℂ] Module.End ℂ V), Formalism.BasicNotions.TH.IsLieAct act → ∀ (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ), (∀ (x y : V), Star.star (((ip : V → V →ₗ[ℂ] ℂ) x : V → ℂ) y) = ((ip : V → V →ₗ[ℂ] ℂ) y : V → ℂ) x) → (∀ (x : V), x ≠ (0 : V) → (0 : ℝ) < Complex.re (((ip : V → V →ₗ[ℂ] ℂ) x : V → ℂ) x)) → (∀ (Z : Formalism.BasicNotions.TH.Mat p q) (x y : V), ((ip : V → V →ₗ[ℂ] ℂ) (((act : Formalism.BasicNotions.TH.Mat p q → Module.End ℂ V) Z : V → V) x) : V → ℂ) y = ((ip : V → V →ₗ[ℂ] ℂ) x : V → ℂ) (((act : Formalism.BasicNotions.TH.Mat p q → Module.End ℂ V) (Formalism.BasicNotions.TH.adjZ Z) : V → V) y)) → ∀ {lam : Formalism.BasicNotions.TH.Ix p q → ℚ}, Formalism.BasicNotions.TH.IsParam lam → Formalism.BasicNotions.TH.GapGt lam ((↑(p + q) : ℝ) ^ (3 : ℕ) / (24 : ℝ) + (1 : ℝ)) → Formalism.BasicNotions.TH.GapGt lam ((↑(p + q) : ℝ) - (1 : ℝ)) → ∀ (u : V), (∃ (W : Submodule ℂ V), FiniteDimensional ℂ ↥W ∧ u ∈ W ∧ Formalism.BasicNotions.TH.KStable act W) → u ∈ Formalism.BasicNotions.TH.hwSub act (Formalism.BasicNotions.TH.blattner lam) → (Formalism.BasicNotions.TH.casimir act : V → V) u = (↑(Formalism.BasicNotions.TH.normSq lam - Formalism.BasicNotions.TH.rhoSq (p + q)) : ℂ) • u → (∀ Q ≤ GlobalTheory.FockAlg.genSub act {u}, (∀ (Z : Formalism.BasicNotions.TH.Mat p q), ∀ y ∈ Q, ((act : Formalism.BasicNotions.TH.Mat p q → Module.End ℂ V) Z : V → V) y ∈ Q) → u ∉ Q → Q = ⊥) ∧ ∀ (μ : Formalism.BasicNotions.TH.Ix p q → ℚ), ∃ (S : Submodule ℂ V), FiniteDimensional ℂ ↥S ∧ ∀ x ∈ GlobalTheory.FockAlg.genSub act {u}, x ∈ Formalism.BasicNotions.TH.hwSub act μ → x ∈ S := by sorry
