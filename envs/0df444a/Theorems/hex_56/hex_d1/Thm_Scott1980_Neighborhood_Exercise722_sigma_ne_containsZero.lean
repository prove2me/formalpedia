-- Prove2me | Theorems.hex_56.hex_d1.Thm_Scott1980_Neighborhood_Exercise722_sigma_ne_containsZero
-- name    : Scott1980.Neighborhood.Exercise722.sigma_ne_containsZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:45.771445+00:00
-- url     : https://prove2.me/theorems/56d1ff94-ed78-5ace-88bd-9b5542b1a556
-- title:
--   Exercise722: sigma ne contains Zero
-- statement:
--   **The emptiness decider cannot decide relation (i).** `Σ ≠ "contains 0"`, witnessed by `[1] ∈ Σ`
--   but `[1] ∉ Σ·{0}·Σ`. To *decide* this inequality one must detect a word in `Σ ∩ ("contains 0")ᶜ` —
--   i.e. in the complement language `{1}*` — but `{1}*` is **not** expressible in the fragment (no
--   complement, no star other than the full `Σ`). Hence no fragment-emptiness query exposes the
--   difference: deciding equivalence needs machinery (a product/complement DFA, or a derivative
--   bisimulation) that goes strictly beyond emptiness of fragment expressions.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L262-L266
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L262-L266

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.sigma_ne_containsZero : denote .sigma ≠ denote containsZero := by sorry
