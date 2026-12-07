-- Prove2me | Theorems.hex_cb.hex_db.Thm_GlobalTheory_CompanionTheory_HalfWeight_continuous_ee
-- name    : GlobalTheory.CompanionTheory.HalfWeight.continuous_ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:39.107388+00:00
-- url     : https://prove2.me/theorems/cbdbb8c9-30ef-565e-9240-001c2b4d65bd
-- title:
--   Half Weight: continuous ee
-- statement:
--   The Half Weight construction uses the continuous ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnPhi.lean#L65-L66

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

theorem GlobalTheory.CompanionTheory.HalfWeight.continuous_ee (ξ : ℝ) : Continuous fun t : ℝ => ee (-((ξ : ℂ) * t)) := by sorry
