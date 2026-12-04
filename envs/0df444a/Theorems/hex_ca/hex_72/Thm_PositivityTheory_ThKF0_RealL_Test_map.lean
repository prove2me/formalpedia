-- Prove2me | Theorems.hex_ca.hex_72.Thm_PositivityTheory_ThKF0_RealL_Test_map
-- name    : PositivityTheory.ThKF0.RealL.Test.map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:11:12.885758+00:00
-- url     : https://prove2.me/theorems/ca729e06-9e30-529e-845e-6b2ecd70b12a
-- title:
--   Test: map
-- statement:
--   The Test construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L128-L135

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E]

theorem PositivityTheory.ThKF0.RealL.Test.map {S S' : Set (E × E)} (h : Test S) (U : SchwartzMap E ℂ →L[ℂ] SchwartzMap E ℂ) (hU : Function.Surjective U)
    (φ : E × E → E × E) (hφ : ∀ w f g, Rel w f g → Rel (φ w) (U f) (U g)) (hS : ∀ w ∈ S, φ w ∈ S') : Test S' := by sorry
