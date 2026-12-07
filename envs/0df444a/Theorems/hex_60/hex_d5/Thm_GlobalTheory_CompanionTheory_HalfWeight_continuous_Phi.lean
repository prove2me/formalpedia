-- Prove2me | Theorems.hex_60.hex_d5.Thm_GlobalTheory_CompanionTheory_HalfWeight_continuous_Phi
-- name    : GlobalTheory.CompanionTheory.HalfWeight.continuous_Phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:43.03576+00:00
-- url     : https://prove2.me/theorems/60d508ea-c331-5888-9583-0e5236cbb41a
-- title:
--   Half Weight: continuous Phi
-- statement:
--   The Half Weight construction uses the continuous Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L119-L126

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.continuous_Phi (a b : ℝ) {s : ℂ} (h : 1 < s.re + a + b) :
    Continuous fun ξ : ℝ => Phi (s / 2 + a) (s / 2 + b) ξ := by sorry
