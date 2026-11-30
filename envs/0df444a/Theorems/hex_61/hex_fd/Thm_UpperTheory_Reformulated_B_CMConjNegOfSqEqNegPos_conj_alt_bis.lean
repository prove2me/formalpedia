-- Prove2me | Theorems.hex_61.hex_fd.Thm_UpperTheory_Reformulated_B_CMConjNegOfSqEqNegPos_conj_alt_bis
-- name    : UpperTheory.Reformulated.B.CMConjNegOfSqEqNegPos.conj_alt_bis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:18.985406+00:00
-- url     : https://prove2.me/theorems/61fd8b8a-2177-43bd-8092-2d9a9da5b4e1
-- title:
--   CMConj Neg Of Sq Eq Neg Pos: conj alt bis
-- statement:
--   The CMConj Neg Of Sq Eq Neg Pos construction uses the conj alt bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateElement.lean#L3-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateElement.lean#L3-L26

import Mathlib
import Definitions.hex_b4.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CMConjNegOfSqEqNegPos.conj_alt_bis :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E]
    [inst_2 : NumberField.IsCMField E] {d : ℕ},
    (0 : ℕ) < d → ∀ {x : E}, x ^ (2 : ℕ) = -(↑d : E) → (NumberField.IsCMField.complexConj E : E → E) x = -x := by sorry
