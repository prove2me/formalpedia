-- Prove2me | Theorems.hex_7e.hex_b5.Thm_GlobalTheory_CompanionTheory_HalfIntegral_continuous_ee
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.continuous_ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:43.16579+00:00
-- url     : https://prove2.me/theorems/7eb55bce-bf3a-5d4f-8f87-1f0abbf47530
-- title:
--   Half Integral: continuous ee
-- statement:
--   The Half Integral construction uses the continuous ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L124-L125

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S MeasureTheory Complex Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral

theorem GlobalTheory.CompanionTheory.HalfIntegral.continuous_ee (ξ : ℝ) : Continuous fun t : ℝ => ee (-(ξ * t)) := by sorry
