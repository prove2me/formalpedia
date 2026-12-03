-- Prove2me | Theorems.hex_af.hex_12.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux11__759eca244d23
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux11__759eca244d23
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T21:27:34.379681+00:00
-- url     : https://prove2.me/theorems/af128073-c095-5135-8c77-4c1782fed747
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux11  759eca244d23: P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux11  759eca244d23
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux11  759eca244d23 construction uses the P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux11  759eca244d23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L92-L97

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux11__759eca244d23.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R],
      (if (1 : ℤˣ) = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R) =
        (1 : MulAut (GL (Fin m) R)) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalConjugation».«aux11».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux11__759eca244d23
