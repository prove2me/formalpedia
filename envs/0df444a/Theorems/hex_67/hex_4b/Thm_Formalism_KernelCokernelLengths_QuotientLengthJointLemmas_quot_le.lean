-- Prove2me | Theorems.hex_67.hex_4b.Thm_Formalism_KernelCokernelLengths_QuotientLengthJointLemmas_quot_le
-- name    : Formalism.KernelCokernelLengths.QuotientLengthJointLemmas.quot_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:31:14.60505+00:00
-- url     : https://prove2.me/theorems/674b2ad8-b82e-411e-aa3f-5ccc9f26ad9d
-- title:
--   Quotient Length Joint Lemmas: quot le
-- statement:
--   The Quotient Length Joint Lemmas construction uses the quot le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/LemmaDJoint.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/LemmaDJoint.lean#L7-L40

import Definitions.hex_fd.hex_3b.Def_Formalism_JumpKernelCokernel_LemmaDJoint
import Definitions.hex_22.hex_78.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LenSplit
import Definitions.hex_0f.hex_2f.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCoker
import Definitions.hex_cf.hex_a2.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LemmaDJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.QuotientLengthJointLemmas

theorem Formalism.KernelCokernelLengths.QuotientLengthJointLemmas.quot_le (O : Type) [CommRing O] (R : Type) [AddCommGroup R] [Module O R]
    (π : Module.End O R) (R' R'' : Submodule O R) (B : Type) [AddCommGroup B] [Module O B]
    (πB : Module.End O B) (j : ↥R'' →ₗ[O] B)
    (hstab : R''.map π ≤ R'') (hker : LinearMap.ker j = R'.comap R''.subtype)
    (hj : ∀ (x : ↥R'') (hx : π x ∈ R''), j ⟨π x, hx⟩ = πB (j x)) :
    Module.length O (↥R'' ⧸ (R' ⊔ R''.map π).comap R''.subtype) ≤
      Module.length O (↥(LinearMap.range j) ⧸
        ((LinearMap.range j).map πB).comap (LinearMap.range j).subtype) := by sorry
