-- Prove2me | Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
-- name    : NUS.Bernoulli.piOptionEquivProd_symm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:11.697812+00:00
-- url     : https://prove2.me/theorems/75339e10-49bf-4795-a946-96aaf4c00d18
-- title:
--   Bernoulli: pi Option Equiv Prod symm apply
-- statement:
--   The Bernoulli construction uses the pi Option Equiv Prod symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L55-L59
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L55-L59

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.piOptionEquivProd_symm_apply {i : Type*} (b : Bool) (a : i → Bool) :
    (Equiv.piOptionEquivProd (β := fun _ : Option i => Bool)).symm (b, a) =
      optionOutcome b a := by sorry
