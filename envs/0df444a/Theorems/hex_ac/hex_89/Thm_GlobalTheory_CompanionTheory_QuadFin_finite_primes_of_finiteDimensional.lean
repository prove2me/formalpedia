-- Prove2me | Theorems.hex_ac.hex_89.Thm_GlobalTheory_CompanionTheory_QuadFin_finite_primes_of_finiteDimensional
-- name    : GlobalTheory.CompanionTheory.QuadFin.finite_primes_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:03.829702+00:00
-- url     : https://prove2.me/theorems/ac89c2ff-16bb-4ecf-8f68-daa7bd151ac4
-- title:
--   Quad Fin: finite primes of finite Dimensional
-- statement:
--   The Quad Fin construction uses the finite primes of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L68-L88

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

theorem GlobalTheory.CompanionTheory.QuadFin.finite_primes_of_finiteDimensional (E : Type*) [Field E] [CharZero E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] : {p : ℕ | p.Prime ∧ ∃ x : E, x ^ 2 = -(p : E)}.Finite := by sorry
