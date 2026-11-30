-- Prove2me | Theorems.hex_cc.hex_89.Thm_P2M_UpperTheory_Reformulated_B_Yzb2_aux1__aef71f61c67f
-- name    : P2M_UpperTheory_Reformulated_B_Yzb2_aux1__aef71f61c67f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:27:30.933135+00:00
-- url     : https://prove2.me/theorems/cc899155-7e12-55e4-82ff-eb5120bc7d88
-- title:
--   P2 M Upper Theory Reformulated B Yzb2 aux1  aef71f61c67f: P2 M Upper Theory Reformulated B Yzb2 aux1  aef71f61c67f
-- statement:
--   The P2 M Upper Theory Reformulated B Yzb2 aux1  aef71f61c67f construction uses the P2 M Upper Theory Reformulated B Yzb2 aux1  aef71f61c67f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LidxFinite.lean#L3-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LidxFinite.lean#L3-L12

import Mathlib
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Yzb2_aux1__aef71f61c67f.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) {x y : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → x + y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by sorry

alias «UpperTheory».«Reformulated».«B».«Yzb2».«aux1».«» := P2M_UpperTheory_Reformulated_B_Yzb2_aux1__aef71f61c67f
