-- Prove2me | Theorems.hex_b8.hex_9b.Thm_Formalism_KernelCokernelLengths_KernelCokernelLemmas_main
-- name    : Formalism.KernelCokernelLengths.KernelCokernelLemmas.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:30:26.399308+00:00
-- url     : https://prove2.me/theorems/b89b7e9d-fe69-4e5e-b1b9-74a912b87fa9
-- title:
--   Kernel Cokernel Lemmas: main
-- statement:
--   The Kernel Cokernel Lemmas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/KerCoker.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/KerCoker.lean#L5-L37

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_0f.hex_2f.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCoker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.KernelCokernelLemmas

theorem Formalism.KernelCokernelLengths.KernelCokernelLemmas.main (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
    (hM : Module.length O M ≠ ⊤) (f : Module.End O M) (N : Submodule O M) (hN : N.map f ≤ N) :
    Module.length O (↥N ⧸ (N.map f).comap N.subtype) ≤ Module.length O (LinearMap.ker f) := by sorry
