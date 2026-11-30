-- Prove2me | Theorems.hex_a8.hex_7a.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_len_pow
-- name    : Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.len_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:33:08.533133+00:00
-- url     : https://prove2.me/theorems/a87a4c43-5062-449c-a837-41617e61a556
-- title:
--   Torsion Kernel Sum Lemmas: len pow
-- statement:
--   The Torsion Kernel Sum Lemmas construction uses the len pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L11-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L11-L61

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.len_pow [IsDomain O] (ℓ : O) (hℓ : ℓ ≠ 0) (k : ℕ) :
    Module.length O (O ⧸ Ideal.span {ℓ ^ k}) = (k : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := by sorry
