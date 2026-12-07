-- Prove2me | Theorems.hex_c3.hex_64.Thm_GlobalTheory_CompanionTheory_HalfIntegral_hasDerivAt_KK
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.hasDerivAt_KK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:06.119144+00:00
-- url     : https://prove2.me/theorems/c364386a-214c-5958-8e5b-ce80ac8212b9
-- title:
--   Half Integral: has Deriv At KK
-- statement:
--   The Half Integral construction uses the has Deriv At KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L30-L42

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

theorem GlobalTheory.CompanionTheory.HalfIntegral.hasDerivAt_KK (α β : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => KK α β 1 u)
      (I * α * KK (α + 1) β 1 t - I * β * KK α (β + 1) 1 t) t := by sorry
