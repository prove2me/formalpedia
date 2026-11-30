-- Prove2me | Theorems.hex_b0.hex_90.Thm_P2M_UpperTheory_Reformulated_B_Yzb1_aux3__0316d1b79841
-- name    : P2M_UpperTheory_Reformulated_B_Yzb1_aux3__0316d1b79841
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:59.68114+00:00
-- url     : https://prove2.me/theorems/b090a133-65c6-5245-85f0-37ad24429613
-- title:
--   P2 M Upper Theory Reformulated B Yzb1 aux3  0316d1b79841: P2 M Upper Theory Reformulated B Yzb1 aux3  0316d1b79841
-- statement:
--   The P2 M Upper Theory Reformulated B Yzb1 aux3  0316d1b79841 construction uses the P2 M Upper Theory Reformulated B Yzb1 aux3  0316d1b79841 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocLenEqZero.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocLenEqZero.lean#L20-L27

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

theorem P2M_UpperTheory_Reformulated_B_Yzb1_aux3__0316d1b79841.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) (r : R) {x : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → r • x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by sorry

alias «UpperTheory».«Reformulated».«B».«Yzb1».«aux3».«» := P2M_UpperTheory_Reformulated_B_Yzb1_aux3__0316d1b79841
