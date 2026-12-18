-- Prove2me | Theorems.hex_b3.hex_d4.Thm_UpperTheory_exists_rat_unit_factorization_finiteAdelesAwayP
-- name    : UpperTheory.exists_rat_unit_factorization_finiteAdelesAwayP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:08:39.079528+00:00
-- url     : https://prove2.me/theorems/b3d4a742-8ad4-51c4-831d-30d064156039
-- title:
--   Upper Theory: exists rat unit factorization finite Adeles Away P
-- statement:
--   The Upper Theory construction uses the exists rat unit factorization finite Adeles Away P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsRatUnitFactorizationFiniteAdelesAwayP.lean#L226-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsRatUnitFactorizationFiniteAdelesAwayP.lean#L226-L260

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_06.hex_f7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsRatUnitFactorizationFiniteAdelesAwayP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem UpperTheory.exists_rat_unit_factorization_finiteAdelesAwayP :
    ∀ (p : ℕ) [Fact p.Prime] (c : (AfP p)ˣ) (s : ℚ), 0 < s → ∃ (s₁ : ℚ) (ε : (AfP p)ˣ) (a b : ℕ), 0 < s₁ ∧ IsIntAf (ε : AfP p) ∧ IsIntAf ((ε⁻¹ : (AfP p)ˣ) : AfP p) ∧ algebraMap ℚ (AfP p) s₁ = (ε : AfP p) * (c : AfP p) ∧ 0 < a ∧ 0 < b ∧ a.Coprime p ∧ b.Coprime p ∧ s₁ * a = s * b := by sorry
