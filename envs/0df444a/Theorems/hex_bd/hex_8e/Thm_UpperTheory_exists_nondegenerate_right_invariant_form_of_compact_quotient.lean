-- Prove2me | Theorems.hex_bd.hex_8e.Thm_UpperTheory_exists_nondegenerate_right_invariant_form_of_compact_quotient
-- name    : UpperTheory.exists_nondegenerate_right_invariant_form_of_compact_quotient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:49.400792+00:00
-- url     : https://prove2.me/theorems/bd8e2e4f-267b-4c8c-910e-6bb24432cfd9
-- title:
--   Upper Theory: exists nondegenerate right invariant form of compact quotient
-- statement:
--   The Upper Theory construction uses the exists nondegenerate right invariant form of compact quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsNondegenerateRightInvariantFormOfCompactQu.lean#L7-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsNondegenerateRightInvariantFormOfCompactQu.lean#L7-L120

import Mathlib
import Definitions.hex_c6.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FdomExistsAll
import Definitions.hex_1a.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteCovolumeUnimodular
import Definitions.hex_1a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfAeFundamentalDomainOfLeftInvariant
import Definitions.hex_05.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNondegenerateRightInvariantFormOfCompactQu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open MeasureTheory

theorem UpperTheory.exists_nondegenerate_right_invariant_form_of_compact_quotient :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] (C : Set G), IsCompact C → (∀ g, ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c) → ∃ B : (G → ℂ) →ₗ⋆[ℂ] (G → ℂ) →ₗ[ℂ] ℂ, (∀ φ : G → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → B φ φ = 0 → φ = 0) ∧ ∀ (x : G) (φ ψ : G → ℂ), Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → Continuous ψ → (∀ γ ∈ Γ, ∀ g, ψ (γ * g) = ψ g) → B (fun g => φ (g * x)) (fun g => ψ (g * x)) = B φ ψ := by sorry
