-- Prove2me | Theorems.hex_9f.hex_73.Thm_Scott1980_Neighborhood_Exercise722_complDFA_accepts
-- name    : Scott1980.Neighborhood.Exercise722.complDFA_accepts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:18.702572+00:00
-- url     : https://prove2.me/theorems/9f73a010-c532-5680-b7d0-df7c6a65c0dd
-- title:
--   Exercise722: compl DFA accepts
-- statement:
--   The complement DFA recognises the set-complement of the original language (over all of `Σ*`).
--   (Choice-free; avoids mathlib's classical `accepts_compl`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L183-L187
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L183-L187

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.complDFA_accepts {σ : Type} (M : DFA Bool σ) (a : SExpr) (h : M.accepts = denote a) :
    (Mᶜ).accepts = (denote a)ᶜ := by sorry
