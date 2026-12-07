-- Prove2me | Theorems.hex_8a.hex_dd.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_integrand
-- name    : GlobalTheory.CompanionTheory.HalfWeight.norm_integrand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:27.368814+00:00
-- url     : https://prove2.me/theorems/8addb2da-db12-5aee-9cd1-d4ec14eb46bf
-- title:
--   Half Weight: norm integrand
-- statement:
--   The Half Weight construction uses the norm integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L90-L92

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

theorem GlobalTheory.CompanionTheory.HalfWeight.norm_integrand (a b : ℝ) (s : ℂ) (ξ t : ℝ) :
    ‖KK (s / 2 + a) (s / 2 + b) 1 t * ee (-((ξ : ℂ) * t))‖ = maj (s.re + a + b) t := by sorry
