-- Prove2me | Theorems.hex_90.hex_d0.Thm_GlobalTheory_CompanionTheory_HalfWeight_differentiable_KK
-- name    : GlobalTheory.CompanionTheory.HalfWeight.differentiable_KK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:32.72779+00:00
-- url     : https://prove2.me/theorems/90d013a6-a442-5ddc-82a1-d4dd8446f847
-- title:
--   Half Weight: differentiable KK
-- statement:
--   The Half Weight construction uses the differentiable KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L79-L88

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

theorem GlobalTheory.CompanionTheory.HalfWeight.differentiable_KK (a b t : ℝ) :
    Differentiable ℂ fun s : ℂ => KK (s / 2 + a) (s / 2 + b) 1 t := by sorry
