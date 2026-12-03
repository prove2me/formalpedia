-- Prove2me | Theorems.hex_6b.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:10.240154+00:00
-- url     : https://prove2.me/theorems/6b9c2142-35a3-5125-8204-7686d41505b4
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Transpose aux2  b247e97a228d: P2 M Upper Theory Reformulated B Antidiagonal Transpose aux2  b247e97a228d
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Transpose aux2  b247e97a228d construction uses the P2 M Upper Theory Reformulated B Antidiagonal Transpose aux2  b247e97a228d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L7-L16

import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalTranspose».«aux2».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d
