-- Prove2me | Theorems.hex_61.hex_5f.Thm_Formalism_KernelCokernelLengths_fil_eq_of_noJump
-- name    : Formalism.KernelCokernelLengths.fil_eq_of_noJump
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:55:52.243464+00:00
-- url     : https://prove2.me/theorems/615f821d-22ae-521e-9126-86ccae756642
-- title:
--   Kernel Cokernel Lengths: fil eq of no Jump
-- statement:
--   The Kernel Cokernel Lengths construction uses the fil eq of no Jump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/InvConst.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/InvConst.lean#L5-L19

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_5b.hex_fe.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_InvConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths

theorem Formalism.KernelCokernelLengths.fil_eq_of_noJump {K D : Type} [Field K] [AddCommGroup D] [Module K D]
    (Fil : ℤ → Submodule K D) (b η : ℕ)
    (hj : ∀ j : ℤ, -(b : ℤ) < j → j < -(η : ℤ) → Fil j = Fil (j + 1)) :
    ∀ k : ℕ, ∀ j : ℤ, -(b : ℤ) < j → j + k = -(η : ℤ) → Fil j = Fil (-(η : ℤ)) := by sorry
