-- Prove2me | Theorems.hex_ac.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_ClearConstants_prime_eq_mul_pow
-- name    : GlobalTheory.CompanionTheory.Ar.ClearConstants.prime_eq_mul_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:59.449026+00:00
-- url     : https://prove2.me/theorems/ac24edc4-ac96-5bc4-b663-fa7c2bea697e
-- title:
--   Clear Constants: prime eq mul pow
-- statement:
--   The Clear Constants construction uses the prime eq mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean#L21-L52

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClearConstants

theorem GlobalTheory.CompanionTheory.Ar.ClearConstants.prime_eq_mul_pow {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {p : ℕ} (hp : p.Prime) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ p) : ∃ w ∈ W, (p : Ω) = w * (ζ - 1) ^ (p - 1) := by sorry
