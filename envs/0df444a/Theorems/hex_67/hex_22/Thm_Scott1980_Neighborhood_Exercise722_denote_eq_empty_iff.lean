-- Prove2me | Theorems.hex_67.hex_22.Thm_Scott1980_Neighborhood_Exercise722_denote_eq_empty_iff
-- name    : Scott1980.Neighborhood.Exercise722.denote_eq_empty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:15.400216+00:00
-- url     : https://prove2.me/theorems/6722928b-ac98-516b-8d06-d1801ec70457
-- title:
--   Exercise722: denote eq empty iff
-- statement:
--   **Definition 7.1 relation (ii) as a reachability problem.** `denote e` is empty iff no accept
--   state of its `Fintype` automaton is reachable. The right-hand side ranges over the finite state set
--   `autState e`; the only non-finite-looking quantifier (`∀ x`) is what a reachability search eliminates.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L224-L233
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L224-L233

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

theorem Scott1980.Neighborhood.Exercise722.denote_eq_empty_iff (e : SExpr) :
    denote e = ∅ ↔ ∀ s ∈ (toNFA e).accept, ∀ x, s ∉ (toNFA e).eval x := by sorry
