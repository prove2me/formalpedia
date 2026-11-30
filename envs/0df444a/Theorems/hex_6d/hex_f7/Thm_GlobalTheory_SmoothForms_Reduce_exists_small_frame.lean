-- Prove2me | Theorems.hex_6d.hex_f7.Thm_GlobalTheory_SmoothForms_Reduce_exists_small_frame
-- name    : GlobalTheory.SmoothForms.Reduce.exists_small_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:59:57.945013+00:00
-- url     : https://prove2.me/theorems/6df75db3-89d6-5e5a-bd0f-70cf6384175f
-- title:
--   Reduce: exists small frame
-- statement:
--   The Reduce construction uses the exists small frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryReductionPolynomialHeightBound.lean#L18-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryReductionPolynomialHeightBound.lean#L18-L119

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce

theorem GlobalTheory.SmoothForms.Reduce.exists_small_frame : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], OrthoSmall E → ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) E) (N₀ N : ℤ), (∀ a b, star (G a b) = G b a) → G.det ≠ 0 → N₀ ≠ 0 → N ≠ 0 → ∃ (S : Set E) (C : ℝ) (k : ℕ), S.Finite ∧ (0 : E) ∉ S ∧ ∀ (Λ : Submodule (NumberField.RingOfIntegers E) (Fin n → E)) (d : ℕ), 0 < d → Λ.FG → (∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ ((N₀ : E) * ∑ a, ∑ b, x a * G a b * star (y b))) → (∀ y : Fin n → E, (∀ x ∈ Λ, IsIntegral ℤ ((N₀ : E) * ∑ a, ∑ b, y a * G a b * star (x b))) → (N : E) • y ∈ Λ) → (∀ i, (Pi.single i (d : E) : Fin n → E) ∈ Λ) → ∃ (P : Matrix (Fin n) (Fin n) E) (δ : Fin n → E), (∀ j, (fun i => P i j) ∈ Λ) ∧ (∀ i, δ i ∈ S) ∧ Pᵀ * G * P.map star = Matrix.diagonal δ ∧ ∀ i j, NumberField.house (P i j) ≤ C * (d : ℝ) ^ k := by sorry
