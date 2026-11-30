-- Prove2me | Theorems.hex_8a.hex_cb.Thm_UpperTheory_Reformulated_B_ConjugateSqrtNeg_conj_sqrt_neg
-- name    : UpperTheory.Reformulated.B.ConjugateSqrtNeg.conj_sqrt_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:32.917494+00:00
-- url     : https://prove2.me/theorems/8acb7b96-0da6-4cad-bfab-36a7201ba53f
-- title:
--   Conjugate Sqrt Neg: conj sqrt neg
-- statement:
--   The Conjugate Sqrt Neg construction uses the conj sqrt neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateSqrtNeg.lean#L3-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateSqrtNeg.lean#L3-L21

import Mathlib
import Definitions.hex_8a.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateSqrtNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ConjugateSqrtNeg.conj_sqrt_neg :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E]
    [inst_2 : NumberField.IsCMField E] (d : ℕ) (x : E),
    (0 : ℕ) < d → x ^ (2 : ℕ) = -(↑d : E) → (NumberField.IsCMField.complexConj E : E → E) x = -x := by sorry
