-- Prove2me | Theorems.hex_c8.hex_1c.Thm_GroundTheory_Automorphic_LineKernel_contDiff_remSum
-- name    : GroundTheory.Automorphic.LineKernel.contDiff_remSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T01:03:32.226008+00:00
-- url     : https://prove2.me/theorems/c81cf7bf-bc52-4da8-8b59-af2ade7b1627
-- title:
--   Line Kernel: cont Diff rem Sum
-- statement:
--   The Line Kernel construction uses the cont Diff rem Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLine.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLine.lean#L170-L176

import Mathlib
import Definitions.hex_85.hex_41.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineBounds
import Definitions.hex_a1.hex_6a.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineLimit
import Definitions.hex_cd.hex_e0.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLine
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
variable {M : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) {a : ℕ → ℝ} (hg : ∀ j, Good M ε j (a j))
include hε hg

theorem GroundTheory.Automorphic.LineKernel.contDiff_remSum : ContDiff ℝ ∞ (remSum (ε := ε) (a := a)) := by sorry
