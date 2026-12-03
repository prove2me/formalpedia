-- Prove2me | Theorems.hex_88.hex_83.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux9__75b59734f5c9
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux9__75b59734f5c9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:14.311121+00:00
-- url     : https://prove2.me/theorems/8883692f-0fb1-5ce6-937e-5f306191b9e1
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Transpose aux9  75b59734f5c9: P2 M Upper Theory Reformulated B Antidiagonal Transpose aux9  75b59734f5c9
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Transpose aux9  75b59734f5c9 construction uses the P2 M Upper Theory Reformulated B Antidiagonal Transpose aux9  75b59734f5c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L103-L111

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux9__75b59734f5c9.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.AntidiagonalTranspose.theta (g * h) = UpperTheory.Reformulated.B.AntidiagonalTranspose.theta g * UpperTheory.Reformulated.B.AntidiagonalTranspose.theta h := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalTranspose».«aux9».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux9__75b59734f5c9
