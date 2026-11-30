-- Prove2me | Theorems.hex_9e.hex_51.Thm_P2M_UpperTheory_Reformulated_B_Yzb1_aux1__10ab66cb40fb
-- name    : P2M_UpperTheory_Reformulated_B_Yzb1_aux1__10ab66cb40fb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:52.526784+00:00
-- url     : https://prove2.me/theorems/9e515776-551d-4004-8bd1-06a82c1ca8a3
-- title:
--   P2 M Upper Theory Reformulated B Yzb1 aux1  10ab66cb40fb: P2 M Upper Theory Reformulated B Yzb1 aux1  10ab66cb40fb
-- statement:
--   The P2 M Upper Theory Reformulated B Yzb1 aux1  10ab66cb40fb construction uses the P2 M Upper Theory Reformulated B Yzb1 aux1  10ab66cb40fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocLenEqZero.lean#L3-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocLenEqZero.lean#L3-L12

import Mathlib
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Yzb1_aux1__10ab66cb40fb.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) {x y : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → x + y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by sorry

alias «UpperTheory».«Reformulated».«B».«Yzb1».«aux1».«» := P2M_UpperTheory_Reformulated_B_Yzb1_aux1__10ab66cb40fb
