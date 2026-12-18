-- Prove2me | Theorems.hex_96.hex_52.Thm_UpperTheory_exists_prime_to_p_multiple_in_range_of_bilinForm
-- name    : UpperTheory.exists_prime_to_p_multiple_in_range_of_bilinForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:19.027517+00:00
-- url     : https://prove2.me/theorems/9652de1f-7f5b-560d-a599-56fb1b34e5ed
-- title:
--   Upper Theory: exists prime to p multiple in range of bilin Form
-- statement:
--   The Upper Theory construction uses the exists prime to p multiple in range of bilin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPrimeToPMultipleInRangeOfBilinForm.lean#L10-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPrimeToPMultipleInRangeOfBilinForm.lean#L10-L78

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_71.hex_9e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FiniteFreeOfBoundedDenominatorsLattice
import Definitions.hex_0b.hex_a7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
import Definitions.hex_73.hex_f6.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDualVectorOfIntegralFunctional
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
import Definitions.hex_10.hex_fd.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPrimeToPMultipleInRangeOfBilinForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo UpperTheory.Gal.W2.Wit
open scoped TensorProduct

theorem UpperTheory.exists_prime_to_p_multiple_in_range_of_bilinForm :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D) (E : LinearMap.BilinForm ℤ X.lat), (∀ u w : X.lat, ((E u w : ℤ) : ℚ) = X.s * X.B (u : VQ D) (w : VQ D)) → ∃ e : ℕ, e.Coprime p ∧ ∀ f : X.lat →ₗ[ℤ] ℤ, ∃ x, E x = e • f := by sorry
