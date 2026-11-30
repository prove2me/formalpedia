-- Prove2me | Theorems.hex_d4.hex_7d.Thm_GroundTheory_Automorphic_LineKernel_integral_iteratedDeriv_mul
-- name    : GroundTheory.Automorphic.LineKernel.integral_iteratedDeriv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:32:17.004265+00:00
-- url     : https://prove2.me/theorems/d47dedd7-e654-4da0-97fc-aa20e6f541df
-- title:
--   Line Kernel: integral iterated Deriv mul
-- statement:
--   The Line Kernel construction uses the integral iterated Deriv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineStage.lean#L95-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineStage.lean#L95-L107

import Mathlib
import Definitions.hex_d2.hex_07.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineKernel
import Definitions.hex_90.hex_68.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Real Function ContinuousLinearMap
open scoped ContDiff Convolution Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.LineKernel

theorem GroundTheory.Automorphic.LineKernel.integral_iteratedDeriv_mul {F ψ : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (p : ℕ) :
    ∫ u, iteratedDeriv p F u * ψ u = (-1) ^ p * ∫ u, F u * iteratedDeriv p ψ u := by sorry
