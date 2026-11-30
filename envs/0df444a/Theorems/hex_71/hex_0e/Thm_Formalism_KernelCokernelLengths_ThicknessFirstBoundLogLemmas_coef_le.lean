-- Prove2me | Theorems.hex_71.hex_0e.Thm_Formalism_KernelCokernelLengths_ThicknessFirstBoundLogLemmas_coef_le
-- name    : Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.coef_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:35:30.029945+00:00
-- url     : https://prove2.me/theorems/710ec9bf-275d-414f-aa3c-b9fa7f2e4294
-- title:
--   Thickness First Bound Log Lemmas: coef le
-- statement:
--   The Thickness First Bound Log Lemmas construction uses the coef le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L7-L9

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
open Filter

theorem Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.coef_le (x : ℝ) (hx : 11 ≤ x) : (2 * x - 1) / (x - 1) ^ 2 ≤ 21 / 100 := by sorry
