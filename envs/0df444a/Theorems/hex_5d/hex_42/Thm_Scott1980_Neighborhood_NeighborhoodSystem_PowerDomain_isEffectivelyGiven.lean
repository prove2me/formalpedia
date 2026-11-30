-- Prove2me | Theorems.hex_5d.hex_42.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PowerDomain_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PowerDomain_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:22.060639+00:00
-- url     : https://prove2.me/theorems/5d422897-8a60-5222-9eb3-d37a8dd67840
-- title:
--   Neighborhood System: Power Domain is Effectively Given
-- statement:
--   **Proposition 7.10 (Scott 1981, PRG-19).** The Smyth power domain `ℙ𝒟` is a neighbourhood system
--   (`PowerDomain`), and it is **effectively given** whenever `𝒟` is. The consistency decider is obtained
--   from `𝒟`'s presentation inside the `Nonempty` proof (extraction into a `Prop` needs no choice).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition710.lean#L477-L484
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition710.lean#L477-L484

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
import Mathlib.Tactic
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.NeighborhoodSystem.PowerDomain_isEffectivelyGiven {α : Type*} {V : NeighborhoodSystem α}
    (h : V.IsEffectivelyGiven) : V.PowerDomain.IsEffectivelyGiven := by sorry
