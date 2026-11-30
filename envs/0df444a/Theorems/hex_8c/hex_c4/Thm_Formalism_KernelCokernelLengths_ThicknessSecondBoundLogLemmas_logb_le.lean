-- Prove2me | Theorems.hex_8c.hex_c4.Thm_Formalism_KernelCokernelLengths_ThicknessSecondBoundLogLemmas_logb_le
-- name    : Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas.logb_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:46:36.958493+00:00
-- url     : https://prove2.me/theorems/8cc48cfc-016a-5810-a1cc-3f4d6aa045a9
-- title:
--   Thickness Second Bound Log Lemmas: logb le
-- statement:
--   The Thickness Second Bound Log Lemmas construction uses the logb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickB.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickB.lean#L27-L29

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_c3.hex_06.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas

theorem Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas.logb_le (ℓ : ℕ) (hℓ : 11 ≤ ℓ) (x : ℝ) (hx : 1 ≤ x) :
    Real.logb (ℓ : ℝ) x ≤ Real.log x := by sorry
