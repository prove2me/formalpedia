-- Prove2me | Theorems.hex_ac.hex_a7.Thm_Formalism_KernelCokernelLengths_ThicknessSecondBoundLogLemmas_coef_le
-- name    : Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas.coef_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:46:57.000094+00:00
-- url     : https://prove2.me/theorems/aca77f6b-1cb3-4776-b262-ab697c52eac0
-- title:
--   Thickness Second Bound Log Lemmas: coef le
-- statement:
--   The Thickness Second Bound Log Lemmas construction uses the coef le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickB.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickB.lean#L5-L10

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

theorem Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas.coef_le (ℓ : ℕ) (hℓ : 11 ≤ ℓ) :
    (2 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 2 ≤ 21 / 100 := by sorry
