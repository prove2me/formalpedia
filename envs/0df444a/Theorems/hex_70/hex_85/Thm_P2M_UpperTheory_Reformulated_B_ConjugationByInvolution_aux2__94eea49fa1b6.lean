-- Prove2me | Theorems.hex_70.hex_85.Thm_P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux2__94eea49fa1b6
-- name    : P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux2__94eea49fa1b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:27:45.887407+00:00
-- url     : https://prove2.me/theorems/70856fca-58f4-5704-a9a4-cb0c6cb5ad0e
-- title:
--   P2 M Upper Theory Reformulated B Conjugation By Involution aux2  94eea49fa1b6: P2 M Upper Theory Reformulated B Conjugation By Involution aux2  94eea49fa1b6
-- statement:
--   The P2 M Upper Theory Reformulated B Conjugation By Involution aux2  94eea49fa1b6 construction uses the P2 M Upper Theory Reformulated B Conjugation By Involution aux2  94eea49fa1b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L7-L17

import Mathlib
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux2__94eea49fa1b6.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.ConjugationByInvolution.Jmat R m * UpperTheory.Reformulated.B.ConjugationByInvolution.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«ConjugationByInvolution».«aux2».«» := P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux2__94eea49fa1b6
