-- Prove2me | Theorems.hex_60.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux4__791ba2b86e05
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux4__791ba2b86e05
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:14.428804+00:00
-- url     : https://prove2.me/theorems/609c488c-5dcb-5275-b570-8fc79b7b9992
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Transpose aux4  791ba2b86e05: P2 M Upper Theory Reformulated B Antidiagonal Transpose aux4  791ba2b86e05
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Transpose aux4  791ba2b86e05 construction uses the P2 M Upper Theory Reformulated B Antidiagonal Transpose aux4  791ba2b86e05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L24-L28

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux4__791ba2b86e05.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalTranspose».«aux4».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux4__791ba2b86e05
