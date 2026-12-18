-- Prove2me | Theorems.hex_d7.hex_15.Thm_UpperTheory_den_coprime_iff_of_mul_prime_to_p_ratio
-- name    : UpperTheory.den_coprime_iff_of_mul_prime_to_p_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:08:39.078709+00:00
-- url     : https://prove2.me/theorems/d715cae3-646b-589b-8a62-0da1077c1d33
-- title:
--   Upper Theory: den coprime iff of mul prime to p ratio
-- statement:
--   The Upper Theory construction uses the den coprime iff of mul prime to p ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/DenCoprimeIffOfMulPrimeToPRatio.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/DenCoprimeIffOfMulPrimeToPRatio.lean#L20-L27

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_4b.hex_75.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_DenCoprimeIffOfMulPrimeToPRatio
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem UpperTheory.den_coprime_iff_of_mul_prime_to_p_ratio :
    ∀ (p : ℕ) [Fact p.Prime] (s s₁ : ℚ) (a b : ℕ), 0 < a → 0 < b → a.Coprime p → b.Coprime p → s₁ * a = s * b → ∀ y : ℚ, (s₁ * y).den.Coprime p ↔ (s * y).den.Coprime p := by sorry
