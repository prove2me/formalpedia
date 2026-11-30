-- Prove2me | Theorems.hex_94.hex_d3.Thm_Scott1980_Neighborhood_Exercise722_singleDFA_accepts_denote
-- name    : Scott1980.Neighborhood.Exercise722.singleDFA_accepts_denote
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:33.731282+00:00
-- url     : https://prove2.me/theorems/94d36c98-0c09-5f9a-8602-9339033d7a65
-- title:
--   Exercise722: single DFA accepts denote
-- statement:
--   The Exercise722 construction uses the single DFA accepts denote property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L146-L147
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L146-L147

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.singleDFA_accepts_denote (σ : List Bool) : (singleDFA σ).accepts = denote (.single σ) := by sorry
