-- Prove2me | Theorems.hex_d3.hex_d8.Thm_Scott1980_Neighborhood_Exercise508_bracket_spec
-- name    : Scott1980.Neighborhood.Exercise508.bracket_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:29:13.279522+00:00
-- url     : https://prove2.me/theorems/d3d8895f-fb55-548e-ad4b-0669b1fc913d
-- title:
--   Exercise508: bracket spec
-- statement:
--   **Combinatory completeness (Exercise 5.8, Scott 1981, PRG-19).** The variable-free combinator
--   expression `bracket t` denotes exactly the function `λx.t`: applied to any `x`, it yields `t.denote x`.
--
--   Thus, with `I`, `K`, `S` (and the constants of `t`) available, every `λ`-abstraction can be defined
--   by combining combinators using application as the only mode of combination — Scott's "turning of the
--   tables".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L218-L231
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L218-L231

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8a.hex_86.Def_Scott1980_Neighborhood_Exercise508
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise508
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {αx αa αb : Type*}
  {Vx : NeighborhoodSystem αx} {Va : NeighborhoodSystem αa} {Vb : NeighborhoodSystem αb}

theorem Scott1980.Neighborhood.Exercise508.bracket_spec {X : Dom} {A : Dom} (t : Poly X A) (x : X.sys.Element) :
    (toApproxMap (bracket t).denote).toElementMap x = t.denote x := by sorry
