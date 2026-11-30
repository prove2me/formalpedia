-- Prove2me | Theorems.hex_d9.hex_8e.Thm_GlobalTheory_isIntegrallyClosed_of_conductor_nonZeroDivisor_of_associatedPrimes
-- name    : GlobalTheory.isIntegrallyClosed_of_conductor_nonZeroDivisor_of_associatedPrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:56:55.449341+00:00
-- url     : https://prove2.me/theorems/d98e4310-c5cf-423d-8351-60799f9b398b
-- title:
--   Global Theory: is Integrally Closed of conductor non Zero Divisor of associated Primes
-- statement:
--   The Global Theory construction uses the is Integrally Closed of conductor non Zero Divisor of associated Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegrallyClosedOfConductorNonZeroDivisorOfAss.lean#L8-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegrallyClosedOfConductorNonZeroDivisorOfAss.lean#L8-L68

import Mathlib
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasicOpenEqZeroOfMemIInfPowSmul
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegrallyClosedOfConductorNonZeroDivisorOfAss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.isIntegrallyClosed_of_conductor_nonZeroDivisor_of_associatedPrimes
    (R : Type) [CommRing R] [IsNoetherianRing R] (x : R) (hx : x ∈ nonZeroDivisors R)
    (hloc : ∀ (P : Ideal R) [P.IsPrime], P ∈ associatedPrimes R (R ⧸ Ideal.span {x}) →
      ∃ _ : IsDomain (Localization.AtPrime P), IsIntegrallyClosed (Localization.AtPrime P))
    (hcond : ∀ c : FractionRing R, IsIntegral R c →
      ∃ s : R, algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) x * c) :
    IsIntegrallyClosed R := by sorry
