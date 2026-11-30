-- Prove2me | Theorems.hex_b0.hex_fb.Thm_P2M_UpperTheory_Reformulated_B_Qi33_aux1__3bb6950f6b6f
-- name    : P2M_UpperTheory_Reformulated_B_Qi33_aux1__3bb6950f6b6f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:34.616082+00:00
-- url     : https://prove2.me/theorems/b0fbf013-2693-5278-a845-ff3961bf7de8
-- title:
--   P2 M Upper Theory Reformulated B Qi33 aux1  3bb6950f6b6f: P2 M Upper Theory Reformulated B Qi33 aux1  3bb6950f6b6f
-- statement:
--   The P2 M Upper Theory Reformulated B Qi33 aux1  3bb6950f6b6f construction uses the P2 M Upper Theory Reformulated B Qi33 aux1  3bb6950f6b6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsBasisOfPid.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsBasisOfPid.lean#L3-L16

import Mathlib
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qi33_aux1__3bb6950f6b6f.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) {x y : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → x + y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by sorry

alias «UpperTheory».«Reformulated».«B».«Qi33».«aux1».«» := P2M_UpperTheory_Reformulated_B_Qi33_aux1__3bb6950f6b6f
