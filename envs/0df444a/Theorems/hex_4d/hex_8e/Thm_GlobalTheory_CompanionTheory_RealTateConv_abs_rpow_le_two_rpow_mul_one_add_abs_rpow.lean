-- Prove2me | Theorems.hex_4d.hex_8e.Thm_GlobalTheory_CompanionTheory_RealTateConv_abs_rpow_le_two_rpow_mul_one_add_abs_rpow
-- name    : GlobalTheory.CompanionTheory.RealTateConv.abs_rpow_le_two_rpow_mul_one_add_abs_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:17.395607+00:00
-- url     : https://prove2.me/theorems/4d8e7806-cfce-5180-8970-b7b35c04d62c
-- title:
--   Real Tate Conv: abs rpow le two rpow mul one add abs rpow
-- statement:
--   The Real Tate Conv construction uses the abs rpow le two rpow mul one add abs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightReal.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightReal.lean#L8-L26

import Mathlib
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_7b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv

theorem GlobalTheory.CompanionTheory.RealTateConv.abs_rpow_le_two_rpow_mul_one_add_abs_rpow (r : ℝ) {x : ℝ} (hx : 1 < |x|) :
    |x| ^ r ≤ (2 : ℝ) ^ |r| * (1 + |x|) ^ r := by sorry
