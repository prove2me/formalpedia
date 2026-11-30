-- Prove2me | Theorems.hex_4e.hex_7b.Thm_BalanceSpecification_OneSidedExample_c_mem_code
-- name    : BalanceSpecification.OneSidedExample.c_mem_code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:40:27.422535+00:00
-- url     : https://prove2.me/theorems/4e7bcc3a-b999-4b7b-a4fc-85e70e8b01e3
-- title:
--   One Sided Example: c mem code
-- statement:
--   The One Sided Example construction uses the c mem code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/OneSidedExample.lean#L39-L39
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/OneSidedExample.lean#L39-L39

module
public import Definitions.hex_c9.hex_b1.Def_BalanceSpecificaton_CodedLanguage
public import Definitions.hex_3a.hex_24.Def_BalanceSpecificaton_Specification
public import Mathlib.Tactic
public import Definitions.hex_c4.hex_b6.Def_BalanceSpecificaton_OneSidedExample
set_option autoImplicit true
@[expose] public section
public section
open BalanceSpecification BalanceSpecification.OneSidedExample

theorem BalanceSpecification.OneSidedExample.c_mem_code : [c] ∈ code := by sorry
