-- Prove2me | Theorems.hex_a1.hex_3d.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_coker
-- name    : Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas.coker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:39.252696+00:00
-- url     : https://prove2.me/theorems/a13d9b2e-4814-4650-ac1a-7ac60a4e7b2c
-- title:
--   Kernel Cokernel Equality Lemmas: coker
-- statement:
--   The Kernel Cokernel Equality Lemmas construction uses the coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/KerCokerEq.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/KerCokerEq.lean#L32-L45

import Definitions.hex_36.hex_ed.Def_Formalism_JumpKernelCokernel_KerCokerEq
import Definitions.hex_c0.hex_63.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCokerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas

theorem Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas.coker (O : Type) [CommRing O] (M M' : Type) [AddCommGroup M] [Module O M]
    [AddCommGroup M'] [Module O M'] (f : Module.End O M) (f' : Module.End O M')
    (g : M →ₗ[O] M') (hg : Function.Surjective g) (hc : g ∘ₗ f = f' ∘ₗ g) :
    Module.length O (M' ⧸ LinearMap.range f') ≤ Module.length O (M ⧸ LinearMap.range f) := by sorry
