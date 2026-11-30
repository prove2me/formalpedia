-- Prove2me | Theorems.hex_84.hex_65.Thm_Scott1980_Neighborhood_Exercise722_nfa_accepts_nonempty_iff
-- name    : Scott1980.Neighborhood.Exercise722.nfa_accepts_nonempty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:29.230389+00:00
-- url     : https://prove2.me/theorems/84654dfa-84fd-5bd6-a166-0bbe3b7995e2
-- title:
--   Exercise722: nfa accepts nonempty iff
-- statement:
--   A nonempty accepted language ⟺ some accept state is reachable by reading some word.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L215-L219
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L215-L219

import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
import Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable {σ : Type}

theorem Scott1980.Neighborhood.Exercise722.nfa_accepts_nonempty_iff (M : NFA Bool σ) :
    M.accepts.Nonempty ↔ ∃ s ∈ M.accept, ∃ x, s ∈ M.eval x := by sorry
