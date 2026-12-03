-- Prove2me | Theorems.hex_ba.hex_e3.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux4__e9b998c674e2
-- name    : P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux4__e9b998c674e2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:16.821893+00:00
-- url     : https://prove2.me/theorems/bae3d57d-a8b7-5422-9dae-67b256d3b1ed
-- title:
--   P2 M Upper Theory Reformulated B Theta Involution aux4  e9b998c674e2: P2 M Upper Theory Reformulated B Theta Involution aux4  e9b998c674e2
-- statement:
--   The P2 M Upper Theory Reformulated B Theta Involution aux4  e9b998c674e2 construction uses the P2 M Upper Theory Reformulated B Theta Involution aux4  e9b998c674e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L27-L31

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux4__e9b998c674e2.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«ThetaInvolution».«aux4».«» := P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux4__e9b998c674e2
