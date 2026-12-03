-- Prove2me | Theorems.hex_b2.hex_03.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux4__9f3ac5b3a29c
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux4__9f3ac5b3a29c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T21:27:34.4032+00:00
-- url     : https://prove2.me/theorems/b203e622-469e-5f58-afda-120fbd54c688
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux4  9f3ac5b3a29c: P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux4  9f3ac5b3a29c
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux4  9f3ac5b3a29c construction uses the P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux4  9f3ac5b3a29c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L24-L28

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux4__9f3ac5b3a29c.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalConjugation».«aux4».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux4__9f3ac5b3a29c
