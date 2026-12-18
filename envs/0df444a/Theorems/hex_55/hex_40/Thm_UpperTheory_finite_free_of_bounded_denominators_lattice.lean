-- Prove2me | Theorems.hex_55.hex_40.Thm_UpperTheory_finite_free_of_bounded_denominators_lattice
-- name    : UpperTheory.finite_free_of_bounded_denominators_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:24:13.565243+00:00
-- url     : https://prove2.me/theorems/5540be33-6603-5c43-94f3-0cb9020e0fe2
-- title:
--   Upper Theory: finite free of bounded denominators lattice
-- statement:
--   The Upper Theory construction uses the finite free of bounded denominators lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/FiniteFreeOfBoundedDenominatorsLattice.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/FiniteFreeOfBoundedDenominatorsLattice.lean#L16-L46

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_71.hex_9e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FiniteFreeOfBoundedDenominatorsLattice
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem UpperTheory.finite_free_of_bounded_denominators_lattice :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D), (∃ d : ℕ, 0 < d ∧ ∀ w ∈ X.lat, ∃ a : D.La, d • w = (1 : ℚ) ⊗ₜ[ℤ] a) → Module.Finite ℤ X.lat ∧ Module.Free ℤ X.lat := by sorry
