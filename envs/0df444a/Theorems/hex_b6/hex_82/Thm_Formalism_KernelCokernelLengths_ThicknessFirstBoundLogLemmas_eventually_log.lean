-- Prove2me | Theorems.hex_b6.hex_82.Thm_Formalism_KernelCokernelLengths_ThicknessFirstBoundLogLemmas_eventually_log
-- name    : Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.eventually_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:51:35.65373+00:00
-- url     : https://prove2.me/theorems/b6826140-a307-4e55-a328-b419840e0beb
-- title:
--   Thickness First Bound Log Lemmas: eventually log
-- statement:
--   The Thickness First Bound Log Lemmas construction uses the eventually log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L26-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L26-L59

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

theorem Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.eventually_log (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 13 + 2 * Real.log (4 * (n : ℝ)) ≤ c * n := by sorry
