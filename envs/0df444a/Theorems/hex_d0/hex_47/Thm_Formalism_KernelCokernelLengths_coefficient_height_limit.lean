-- Prove2me | Theorems.hex_d0.hex_47.Thm_Formalism_KernelCokernelLengths_coefficient_height_limit
-- name    : Formalism.KernelCokernelLengths.coefficient_height_limit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:28:45.997211+00:00
-- url     : https://prove2.me/theorems/d047a79b-bf9b-54b3-85df-f5b6fc3f210a
-- title:
--   Kernel Cokernel Lengths: coefficient height limit
-- statement:
--   The Kernel Cokernel Lengths construction uses the coefficient height limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/HCoefLim.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/HCoefLim.lean#L28-L54

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas

theorem Formalism.KernelCokernelLengths.coefficient_height_limit : Formalism.KernelCokernelLengths.HCoefLim := by sorry
