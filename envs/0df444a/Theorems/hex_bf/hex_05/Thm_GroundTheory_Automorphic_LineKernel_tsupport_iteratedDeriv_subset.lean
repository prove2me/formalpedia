-- Prove2me | Theorems.hex_bf.hex_05.Thm_GroundTheory_Automorphic_LineKernel_tsupport_iteratedDeriv_subset
-- name    : GroundTheory.Automorphic.LineKernel.tsupport_iteratedDeriv_subset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:32:24.685544+00:00
-- url     : https://prove2.me/theorems/bf056f63-fc29-4774-bd63-63ed96abc7be
-- title:
--   Line Kernel: tsupport iterated Deriv subset
-- statement:
--   The Line Kernel construction uses the tsupport iterated Deriv subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineBounds.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineBounds.lean#L15-L19

import Mathlib
import Definitions.hex_90.hex_68.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineStage
import Definitions.hex_85.hex_41.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineBounds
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
open scoped ContDiff Convolution Pointwise FourierTransform
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.LineKernel

theorem GroundTheory.Automorphic.LineKernel.tsupport_iteratedDeriv_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (m : ℕ) : tsupport (iteratedDeriv m f) ⊆ tsupport f := by sorry
