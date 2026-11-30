-- Prove2me | Theorems.hex_76.hex_c8.Thm_UpperTheory_Reformulated_B_CMConjugationOfSqrtNeg_conj_alt_bis
-- name    : UpperTheory.Reformulated.B.CMConjugationOfSqrtNeg.conj_alt_bis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:35.503407+00:00
-- url     : https://prove2.me/theorems/76c8582e-b4cb-465d-abc9-b4dcb12d254b
-- title:
--   CMConjugation Of Sqrt Neg: conj alt bis
-- statement:
--   The CMConjugation Of Sqrt Neg construction uses the conj alt bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Conjugation.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Conjugation.lean#L21-L30

import Mathlib
import Definitions.hex_9b.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Conjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CMConjugationOfSqrtNeg.conj_alt_bis :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E] {d : ℕ} {x : E},
      (0 : ℕ) < d → x ^ (2 : ℕ) = -(↑d : E) → (UpperTheory.Reformulated.B.CMConjugationOfSqrtNeg.conjE E : E → E) x = -x := by sorry
