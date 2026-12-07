-- Prove2me | Theorems.hex_56.hex_ba.Thm_GlobalTheory_CompanionTheory_HalfIntegral_mem_slit
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.mem_slit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:58.353675+00:00
-- url     : https://prove2.me/theorems/56ba6950-ce42-5e05-8818-54b44400a9e6
-- title:
--   Half Integral: mem slit
-- statement:
--   The Half Integral construction uses the mem slit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L14-L17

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

theorem GlobalTheory.CompanionTheory.HalfIntegral.mem_slit (c : ℂ) (hc : c.re = 0) (t : ℝ) : (1 : ℂ) + c * t ∈ slitPlane := by sorry
