-- Prove2me | Theorems.hex_78.hex_d4.Thm_GroundTheory_Automorphic_LineKernel_integral_Kc_le_one
-- name    : GroundTheory.Automorphic.LineKernel.integral_Kc_le_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:38:08.327801+00:00
-- url     : https://prove2.me/theorems/78d4782e-2034-4d44-8910-13d62814cdbc
-- title:
--   Line Kernel: integral Kc le one
-- statement:
--   The Line Kernel construction uses the integral Kc le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineStage.lean#L253-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DixmierMalliavinLineStage.lean#L253-L262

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
variable {a r : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hr : ∀ j, 0 < r j)
include ha hr

theorem GroundTheory.Automorphic.LineKernel.integral_Kc_le_one (n : ℕ) : ∫ t, Kc a r n t ≤ 1 := by sorry
