-- Prove2me | Theorems.hex_5d.hex_c3.Thm_UpperTheory_Reformulated_B_Qk54_tensor_hom_ext
-- name    : UpperTheory.Reformulated.B.Qk54.tensor_hom_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:50.232564+00:00
-- url     : https://prove2.me/theorems/5dc3792a-c990-4ae5-b72b-992e0e4c4f7d
-- title:
--   Qk54: tensor hom ext
-- statement:
--   The Qk54 construction uses the tensor hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TensorHomExt.lean#L3-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TensorHomExt.lean#L3-L18

import Mathlib
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TensorHomExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk54.tensor_hom_ext :
    ∀ {A A' C Ω : Type}
    [inst : CommRing A] [inst_1 : CommRing A'] [inst_2 : CommRing C] [inst_3 : Algebra A A'] [inst_4 : Algebra A C]
    [inst_5 : CommRing Ω] {u v : TensorProduct A C A' →+* Ω},
    (∀ (c : C), (u : TensorProduct A C A' → Ω) (c ⊗ₜ[A] (1 : A')) = (v : TensorProduct A C A' → Ω) (c ⊗ₜ[A] (1 : A'))) →
      (∀ (b : A'), (u : TensorProduct A C A' → Ω) ((1 : C) ⊗ₜ[A] b) = (v : TensorProduct A C A' → Ω) ((1 : C) ⊗ₜ[A] b)) →
        u = v := by sorry
