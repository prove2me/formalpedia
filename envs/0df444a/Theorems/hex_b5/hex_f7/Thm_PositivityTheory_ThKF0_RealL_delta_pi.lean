-- Prove2me | Theorems.hex_b5.hex_f7.Thm_PositivityTheory_ThKF0_RealL_delta_pi
-- name    : PositivityTheory.ThKF0.RealL.delta_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:01.991636+00:00
-- url     : https://prove2.me/theorems/b5f72395-5c50-516d-a003-8683532a710c
-- title:
--   Real L: delta pi
-- statement:
--   The Real L construction uses the delta pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L55-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L55-L87

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.ThKF0.RealL.delta_pi (n : ℕ) (T : SchwartzMap (Fin n → ℝ) ℂ →L[ℂ] ℂ)
    (hT : ∀ (i : Fin n) (c : ℝ) (f g : SchwartzMap (Fin n → ℝ) ℂ), (∀ x, g x = ec (c * x i) * f x) → T g = T f)
    (f : SchwartzMap (Fin n → ℝ) ℂ) (hf : HasCompactSupport (f : (Fin n → ℝ) → ℂ)) (h0 : f 0 = 0) : T f = 0 := by sorry
