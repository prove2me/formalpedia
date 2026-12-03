-- Prove2me | Theorems.hex_d4.hex_ba.Thm_P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux5__d7c8c6f03821
-- name    : P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux5__d7c8c6f03821
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T21:30:04.681019+00:00
-- url     : https://prove2.me/theorems/d4ba6695-0cfb-59a6-a2ae-b631109a94c1
-- title:
--   P2 M Upper Theory Reformulated B Transpose Inverse Theta aux5  d7c8c6f03821: P2 M Upper Theory Reformulated B Transpose Inverse Theta aux5  d7c8c6f03821
-- statement:
--   The P2 M Upper Theory Reformulated B Transpose Inverse Theta aux5  d7c8c6f03821 construction uses the P2 M Upper Theory Reformulated B Transpose Inverse Theta aux5  d7c8c6f03821 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L28-L32

import Mathlib
import Definitions.hex_6f.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransposeInverseTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux5__d7c8c6f03821.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«TransposeInverseTheta».«aux5».«» := P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux5__d7c8c6f03821
