-- Prove2me | Theorems.hex_6f.hex_59.Thm_UpperTheory_exists_denominator_of_lattice
-- name    : UpperTheory.exists_denominator_of_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:37:56.720681+00:00
-- url     : https://prove2.me/theorems/6f592c0f-e594-5067-9d0b-72dcd073089a
-- title:
--   Upper Theory: exists denominator of lattice
-- statement:
--   The Upper Theory construction uses the exists denominator of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsDenominatorOfLattice.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsDenominatorOfLattice.lean#L29-L58

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
import Definitions.hex_9f.hex_54.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowSmulEqOfMemCompletedLattice
import Definitions.hex_ba.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorRationalTensor
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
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

theorem UpperTheory.exists_denominator_of_lattice :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D), ∃ d : ℕ, 0 < d ∧ ∀ w ∈ X.lat, ∃ a : D.La, d • w = (1 : ℚ) ⊗ₜ[ℤ] a := by sorry
