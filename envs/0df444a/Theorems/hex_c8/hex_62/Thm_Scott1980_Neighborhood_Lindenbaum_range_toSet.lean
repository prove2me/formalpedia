-- Prove2me | Theorems.hex_c8.hex_62.Thm_Scott1980_Neighborhood_Lindenbaum_range_toSet
-- name    : Scott1980.Neighborhood.Lindenbaum.range_toSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:27.202339+00:00
-- url     : https://prove2.me/theorems/c86206b8-bf9e-5a64-ac2b-997a161cc284
-- title:
--   Lindenbaum: range to Set
-- statement:
--   **Headline: `Lindenbaum.toSet`'s range is exactly `Exercise813a.lean`'s free Boolean algebra on
--   `ℵ₀` generators, `{X | GeneratedBy generator X}`.** Together with injectivity, `Lindenbaum.toSet`
--   is a bijection `Lindenbaum ≃ {X : Set ℕ // GeneratedBy generator X}` — i.e. `Lindenbaum` *is* (a
--   faithful copy of) the algebra `8.13(a)` already showed `U ≅ᴰ`'s domain of proper filters is built
--   from. This is exactly `8.13`'s parenthetical: "the free Boolean algebra on `ℵ₀`-generators
--   (= the Lindenbaum algebra of propositional calculus)."
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L217-L225
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L217-L225

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Lindenbaum.range_toSet : Set.range Lindenbaum.toSet = {X | GeneratedBy generator X} := by sorry
