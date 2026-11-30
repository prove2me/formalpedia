-- Prove2me | Theorems.hex_57.hex_e5.Thm_GlobalTheory_integral_haar_eq_zero_of_fibre_integrals_eq_zero
-- name    : GlobalTheory.integral_haar_eq_zero_of_fibre_integrals_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:46.994385+00:00
-- url     : https://prove2.me/theorems/57e547f7-c281-4ee6-afb4-138fe71f1893
-- title:
--   Global Theory: integral haar eq zero of fibre integrals eq zero
-- statement:
--   The Global Theory construction uses the integral haar eq zero of fibre integrals eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralHaarEqZeroOfFibreIntegralsEqZero.lean#L6-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralHaarEqZeroOfFibreIntegralsEqZero.lean#L6-L59

import Mathlib
import Definitions.hex_79.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHaarEqZeroOfFibreIntegralsEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.integral_haar_eq_zero_of_fibre_integrals_eq_zero :
    ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H), μ.IsHaarMeasure → ∀ (P Q : Subgroup H), IsClosed (P : Set H) → IsClosed (Q : Set H) → (∀ p ∈ P, ∀ q ∈ Q, p * q = q * p) → (∀ h, ∃ p ∈ P, ∃ q ∈ Q, h = p * q) → (∀ h, h ∈ P → h ∈ Q → h = 1) → ∀ F : H → ℂ, (∀ ν : Measure P, ν.IsHaarMeasure → ∀ q ∈ Q, ∫ p, F ((p : H) * q) ∂ν = 0) → ∫ h, F h ∂μ = 0 := by sorry
