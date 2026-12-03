-- Prove2me | Theorems.hex_da.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux5__9266b1280056
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux5__9266b1280056
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T21:27:32.419703+00:00
-- url     : https://prove2.me/theorems/da4ec3aa-82af-555a-a4dd-452770e86ffd
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux5  9266b1280056: P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux5  9266b1280056
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux5  9266b1280056 construction uses the P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux5  9266b1280056 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L30-L34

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux5__9266b1280056.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalConjugation».«aux5».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux5__9266b1280056
