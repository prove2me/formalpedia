-- Prove2me | Theorems.hex_8f.hex_9f.Thm_BalanceSpecification_shortWords_card_pos
-- name    : BalanceSpecification.shortWords_card_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:53:44.212814+00:00
-- url     : https://prove2.me/theorems/8f9ff3b7-c1f1-4155-b383-7346aebd14a9
-- title:
--   Balance Specification: short Words card pos
-- statement:
--   The Balance Specification construction uses the short Words card pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/Specification.lean#L34-L36
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/Specification.lean#L34-L36

module
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Definitions.hex_2c.hex_74.Def_BalanceSpecificaton_LanguageProperties
public import Mathlib.Tactic
public import Definitions.hex_3a.hex_24.Def_BalanceSpecificaton_Specification
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
variable {A : Type*} [Fintype A] {L : Set (Word A)}

theorem BalanceSpecification.shortWords_card_pos (N : ℕ) : 0 < (shortWords (A := A) N).card := by sorry
