-- Prove2me | Theorems.hex_c5.hex_eb.Thm_Formalism_ExponentWindows_card_le_two_of_no_three
-- name    : Formalism.ExponentWindows.card_le_two_of_no_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:13:39.845161+00:00
-- url     : https://prove2.me/theorems/c5eb384e-59a4-4485-85fe-715431e0b216
-- title:
--   Exponent Windows: card le two of no three
-- statement:
--   The Exponent Windows construction uses the card le two of no three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L266-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L266-L282

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop}

theorem Formalism.ExponentWindows.card_le_two_of_no_three (P : ℕ → Prop) [DecidablePred P] (s : Finset ℕ)
    (h : ∀ a b c, a < b → b < c → a ∈ s → b ∈ s → c ∈ s → P a → P b → P c → False) :
    (s.filter P).card ≤ 2 := by sorry
