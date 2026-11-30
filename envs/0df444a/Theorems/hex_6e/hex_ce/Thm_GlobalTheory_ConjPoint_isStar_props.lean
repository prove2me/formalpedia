-- Prove2me | Theorems.hex_6e.hex_ce.Thm_GlobalTheory_ConjPoint_isStar_props
-- name    : GlobalTheory.ConjPoint.isStar_props
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:04.033433+00:00
-- url     : https://prove2.me/theorems/6ecea0ed-544a-5410-98e3-c00924fcaefa
-- title:
--   Conj Point: is Star props
-- statement:
--   The Conj Point construction uses the is Star props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalStarComplexMultiplicationPoints.lean#L233-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalStarComplexMultiplicationPoints.lean#L233-L284

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ConjPoint
open PeriodPair Polynomial WeierstrassCurve
variable {L L' : PeriodPair} {σ : ℂ ≃+* ℂ}
variable {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}

theorem GlobalTheory.ConjPoint.isStar_props (m₂ : L.g₂ ∈ M) (m₃ : L.g₃ ∈ M) (h₂ : L'.g₂ = cj M ρ L.g₂)
    (h₃ : L'.g₃ = cj M ρ L.g₃) :
    (∀ t, IsRat L M t → ∃ t', IsStar L L' M ρ t t') ∧
    (∀ t t₁ t₂, IsStar L L' M ρ t t₁ → (IsStar L L' M ρ t t₂ ↔ t₁ - t₂ ∈ L'.lattice)) ∧
    (∀ t t' u u', IsStar L L' M ρ t t' → IsStar L L' M ρ u u' →
      IsStar L L' M ρ (t + u) (t' + u')) ∧
    (∀ α ∈ M, (∀ l ∈ L.lattice, α * l ∈ L.lattice) → ∀ t t', IsStar L L' M ρ t t' →
      IsStar L L' M ρ (α * t) (cj M ρ α * t')) ∧
    (∀ (n : ℕ) t t', IsStar L L' M ρ t t' →
      ((n : ℂ) * t ∈ L.lattice ↔ (n : ℂ) * t' ∈ L'.lattice)) ∧
    (∀ n : ℕ, 0 < n → (∀ t, (n : ℂ) * t ∈ L.lattice → IsRat L M t) →
      ∀ t', (n : ℂ) * t' ∈ L'.lattice → ∃ t, (n : ℂ) * t ∈ L.lattice ∧ IsStar L L' M ρ t t') := by sorry
