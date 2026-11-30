-- Prove2me | Theorems.hex_50.hex_d5.Thm_GlobalTheory_T_integral_haar_eq_zero_of_fibre_integrals_eq_zero_alt
-- name    : GlobalTheory.T.integral_haar_eq_zero_of_fibre_integrals_eq_zero_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:27:19.163581+00:00
-- url     : https://prove2.me/theorems/50d52ad5-742f-40a7-a1d5-51bfc50f3a7e
-- title:
--   T: integral haar eq zero of fibre integrals eq zero alt
-- statement:
--   The T construction uses the integral haar eq zero of fibre integrals eq zero alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralHaarEqZeroOfFibreIntegralsEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralHaarEqZeroOfFibreIntegralsEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_79.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHaarEqZeroOfFibreIntegralsEqZero
import Mathlib
import Definitions.hex_74.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHaarEqZeroOfFibreIntegralsEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_haar_eq_zero_of_fibre_integrals_eq_zero_alt : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H), μ.IsHaarMeasure → ∀ (P Q : Subgroup H), IsClosed (P : Set H) → IsClosed (Q : Set H) → (∀ p ∈ P, ∀ q ∈ Q, p * q = q * p) → (∀ h, ∃ p ∈ P, ∃ q ∈ Q, h = p * q) → (∀ h, h ∈ P → h ∈ Q → h = 1) → ∀ F : H → ℂ, (∀ ν : Measure P, ν.IsHaarMeasure → ∀ q ∈ Q, ∫ p, F ((p : H) * q) ∂ν = 0) → ∫ h, F h ∂μ = 0 := by sorry
