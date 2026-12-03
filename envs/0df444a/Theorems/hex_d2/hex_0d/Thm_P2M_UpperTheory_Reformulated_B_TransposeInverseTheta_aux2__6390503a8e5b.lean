-- Prove2me | Theorems.hex_d2.hex_0d.Thm_P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux2__6390503a8e5b
-- name    : P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux2__6390503a8e5b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:43.01778+00:00
-- url     : https://prove2.me/theorems/d20d8233-4fe3-4325-bd3b-d25ff2c86285
-- title:
--   P2 M Upper Theory Reformulated B Transpose Inverse Theta aux2  6390503a8e5b: P2 M Upper Theory Reformulated B Transpose Inverse Theta aux2  6390503a8e5b
-- statement:
--   The P2 M Upper Theory Reformulated B Transpose Inverse Theta aux2  6390503a8e5b construction uses the P2 M Upper Theory Reformulated B Transpose Inverse Theta aux2  6390503a8e5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L7-L14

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

theorem P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux2__6390503a8e5b.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.TransposeInverseTheta.Jmat R m * UpperTheory.Reformulated.B.TransposeInverseTheta.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«TransposeInverseTheta».«aux2».«» := P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux2__6390503a8e5b
