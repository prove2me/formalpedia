-- Prove2me | Theorems.hex_67.hex_54.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux5__15e34382ccbb
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux5__15e34382ccbb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:14.174537+00:00
-- url     : https://prove2.me/theorems/6754aa33-b903-5a84-831a-5151e312b5f9
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Transpose aux5  15e34382ccbb: P2 M Upper Theory Reformulated B Antidiagonal Transpose aux5  15e34382ccbb
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Transpose aux5  15e34382ccbb construction uses the P2 M Upper Theory Reformulated B Antidiagonal Transpose aux5  15e34382ccbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L30-L34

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux5__15e34382ccbb.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalTranspose».«aux5».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux5__15e34382ccbb
