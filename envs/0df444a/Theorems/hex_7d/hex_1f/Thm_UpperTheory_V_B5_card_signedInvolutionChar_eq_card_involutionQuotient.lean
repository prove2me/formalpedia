-- Prove2me | Theorems.hex_7d.hex_1f.Thm_UpperTheory_V_B5_card_signedInvolutionChar_eq_card_involutionQuotient
-- name    : UpperTheory.V.B5.card_signedInvolutionChar_eq_card_involutionQuotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:04.913853+00:00
-- url     : https://prove2.me/theorems/7d1fdfa9-bf07-431a-97e2-669d7d84b210
-- title:
--   B5: card signed Involution Char eq card involution Quotient
-- statement:
--   The B5 construction uses the card signed Involution Char eq card involution Quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/Chcard.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/Chcard.lean#L29-L51

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_2c.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chcard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.card_signedInvolutionChar_eq_card_involutionQuotient :
    ∀ {Ω : Type} [Field Ω] {Γ : Type} [CommGroup Γ] [Finite Γ] [HasEnoughRootsOfUnity Ω (Monoid.exponent Γ)] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → Fintype.card (Ch Ω c ε) = Fintype.card (Qc c) := by sorry
