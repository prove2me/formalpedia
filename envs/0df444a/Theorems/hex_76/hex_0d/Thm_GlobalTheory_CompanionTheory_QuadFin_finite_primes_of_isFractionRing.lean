-- Prove2me | Theorems.hex_76.hex_0d.Thm_GlobalTheory_CompanionTheory_QuadFin_finite_primes_of_isFractionRing
-- name    : GlobalTheory.CompanionTheory.QuadFin.finite_primes_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:57.48182+00:00
-- url     : https://prove2.me/theorems/760d4188-3ec0-4b5c-b92e-53f8183e80a3
-- title:
--   Quad Fin: finite primes of is Fraction Ring
-- statement:
--   The Quad Fin construction uses the finite primes of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L100-L115

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_c3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FinitePrimesSumSquaresZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuadFin

theorem GlobalTheory.CompanionTheory.QuadFin.finite_primes_of_isFractionRing (A F : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] [Field F] [Algebra A F] [IsFractionRing A F] :
    {p : ℕ | p.Prime ∧ ∃ a b : A, b ≠ 0 ∧ a ^ 2 + (p : A) * b ^ 2 = 0}.Finite := by sorry
