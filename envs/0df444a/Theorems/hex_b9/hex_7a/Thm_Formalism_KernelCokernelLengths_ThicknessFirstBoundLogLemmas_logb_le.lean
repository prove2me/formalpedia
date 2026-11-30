-- Prove2me | Theorems.hex_b9.hex_7a.Thm_Formalism_KernelCokernelLengths_ThicknessFirstBoundLogLemmas_logb_le
-- name    : Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.logb_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:35:31.336072+00:00
-- url     : https://prove2.me/theorems/b97ab974-0e8e-4f34-90ed-ff56dc6ceddd
-- title:
--   Thickness First Bound Log Lemmas: logb le
-- statement:
--   The Thickness First Bound Log Lemmas construction uses the logb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L18-L20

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

theorem Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.logb_le (x y : ℝ) (hx : 11 ≤ x) (hy : 1 ≤ y) : Real.logb x y ≤ Real.log y := by sorry
