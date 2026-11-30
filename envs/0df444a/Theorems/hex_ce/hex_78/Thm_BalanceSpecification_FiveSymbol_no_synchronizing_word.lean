-- Prove2me | Theorems.hex_ce.hex_78.Thm_BalanceSpecification_FiveSymbol_no_synchronizing_word
-- name    : BalanceSpecification.FiveSymbol.no_synchronizing_word
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:11:02.444852+00:00
-- url     : https://prove2.me/theorems/ce78069f-cf87-4037-8315-854b95dab4ee
-- title:
--   Five Symbol: no synchronizing word
-- statement:
--   The example has no synchronizing word, including the empty word.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/FiveSymbol.lean#L550-L556
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/FiveSymbol.lean#L550-L556

module
public import Definitions.hex_02.hex_34.Def_BalanceSpecificaton_Shortlex
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol

theorem BalanceSpecification.FiveSymbol.no_synchronizing_word (w : Word Alphabet) : ¬ IsSynchronizing (language shift) w := by sorry
