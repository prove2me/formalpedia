-- Prove2me | Theorems.hex_83.hex_48.Thm_GlobalTheory_CompanionTheory_Relay_polynomial_field_extension_degree
-- name    : GlobalTheory.CompanionTheory.Relay.polynomial_field_extension_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:05:41.41452+00:00
-- url     : https://prove2.me/theorems/8348e081-16c1-4c66-984d-89b0fa535f02
-- title:
--   Relay: polynomial field extension degree
-- statement:
--   The Relay construction uses the polynomial field extension degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PolynomialFieldExtensionDegree.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PolynomialFieldExtensionDegree.lean#L4-L5

import Mathlib
import Definitions.hex_25.hex_b6.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_PolynomialFractionFieldDegree
import Definitions.hex_a8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolynomialFieldExtensionDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.polynomial_field_extension_degree : ∀ (κ K L I : Type) [Field κ] [Field K] [Field L] [Algebra K L] (ψ : κ ≃+* K) (T : I → L), AlgebraicIndependent K T → ∃ φ : FractionRing (MvPolynomial I κ) →+* L, (∀ a, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.C a)) = algebraMap K L (ψ a)) ∧ (∀ i, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.X i)) = T i) ∧ (letI := φ.toAlgebra; Module.finrank (FractionRing (MvPolynomial I κ)) L) = Module.finrank (IntermediateField.adjoin K (Set.range T)) L := by sorry
