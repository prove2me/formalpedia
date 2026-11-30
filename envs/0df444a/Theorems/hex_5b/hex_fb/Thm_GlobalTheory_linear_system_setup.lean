-- Prove2me | Theorems.hex_5b.hex_fb.Thm_GlobalTheory_linear_system_setup
-- name    : GlobalTheory.linear_system_setup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:34.701252+00:00
-- url     : https://prove2.me/theorems/5bfb44bf-743f-4a89-a0db-c94c28fcb077
-- title:
--   Global Theory: linear system setup
-- statement:
--   The Global Theory construction uses the linear system setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLinearSystemMaximalDegreeFactorization.lean#L70-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLinearSystemMaximalDegreeFactorization.lean#L70-L152

import Mathlib
import Definitions.hex_d7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombinationStatement
import Definitions.hex_f1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurveStatement
import Definitions.hex_58.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLowDegreeCoordsModMulStatement
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDegreeLtTwoCorrectionSimpleZeroStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory.LinSys

theorem GlobalTheory.linear_system_setup : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (N : ℕ) (P₀ : Ideal A), 1 ≤ N → P₀.IsMaximal → ∃ (r : ℕ) (V : Submodule k A) (D : Ideal A) (Q : Fin r → Ideal A) (f₀ : A), (FiniteDimensional k V ∧ (∀ v ∈ V, v ∈ D) ∧ (∀ i, (Q i).IsMaximal) ∧ Function.Injective Q ∧ (∀ i, Q i ≠ P₀) ∧ (∀ i, ¬ D ≤ Q i) ∧ ¬ D ≤ P₀ ∧ f₀ ∈ V ∧ f₀ ≠ 0 ∧ Ideal.span {f₀} = P₀ * D * ∏ i, Q i ^ N ∧ (∀ u : A, ∃ v ∈ V, u - v ∈ P₀ * ∏ i, Q i ^ (N - 1))) ∧ (∀ f ∈ V, f ≠ 0 → Module.finrank k (A ⧸ Ideal.span {f}) ≤ Module.finrank k (A ⧸ Ideal.span {f₀})) := by sorry
