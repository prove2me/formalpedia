-- Prove2me | Theorems.hex_54.hex_da.Thm_GlobalTheory_Mem_NormPrimes_exists_prime_norm_of_two_le
-- name    : GlobalTheory.Mem.NormPrimes.exists_prime_norm_of_two_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:03:14.95508+00:00
-- url     : https://prove2.me/theorems/54dab763-44c7-4319-8005-0b2feb1c3033
-- title:
--   Norm Primes: exists prime norm of two le
-- statement:
--   The Norm Primes construction uses the exists prime norm of two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeElementCongruent.lean#L33-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeElementCongruent.lean#L33-L66

import Mathlib
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyRayDataOfNeZero
import Definitions.hex_98.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitelyManyPrimesInRayClassStatement
import Definitions.hex_b3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayDataNonemptyStatement
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeElementCongruent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.Mem Complex
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormPrimes

theorem GlobalTheory.Mem.NormPrimes.exists_prime_norm_of_two_le (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (h2 : Module.finrank ℚ K = 2) (M : ℕ) (hM : 2 ≤ M) (a : 𝓞 K) (ha : IsCoprime a (M : 𝓞 K)) (N : ℕ) :
    ∃ (π : 𝓞 K) (p : ℕ), p.Prime ∧ N < p ∧ Algebra.norm ℤ π = p ∧ π - a ∈ Ideal.span {(M : 𝓞 K)} := by sorry
