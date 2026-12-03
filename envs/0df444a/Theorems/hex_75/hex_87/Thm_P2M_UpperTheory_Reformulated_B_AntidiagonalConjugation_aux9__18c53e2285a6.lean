-- Prove2me | Theorems.hex_75.hex_87.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux9__18c53e2285a6
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux9__18c53e2285a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T21:27:34.516797+00:00
-- url     : https://prove2.me/theorems/758739f3-6e3c-5b29-ada3-6e724cd44512
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux9  18c53e2285a6: P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux9  18c53e2285a6
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux9  18c53e2285a6 construction uses the P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux9  18c53e2285a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L79-L84

import Mathlib
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux9__18c53e2285a6.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.AntidiagonalConjugation.theta (g * h) = UpperTheory.Reformulated.B.AntidiagonalConjugation.theta g * UpperTheory.Reformulated.B.AntidiagonalConjugation.theta h := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalConjugation».«aux9».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux9__18c53e2285a6
