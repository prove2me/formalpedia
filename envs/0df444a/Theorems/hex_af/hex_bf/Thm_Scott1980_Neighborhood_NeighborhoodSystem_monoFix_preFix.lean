-- Prove2me | Theorems.hex_af.hex_bf.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_preFix
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.monoFix_preFix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:58:42.659921+00:00
-- url     : https://prove2.me/theorems/afbfd05c-7c7a-55ac-809a-1903407f3533
-- title:
--   Neighborhood System: mono Fix pre Fix
-- statement:
--   The key step: `f(b) ⊑ b` where `b = monoFix f ha`, by monotonicity alone.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L77-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L77-L81

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.monoFix_preFix (f : V.Element → V.Element) (hf : Monotone f) {a : V.Element}
    (ha : f a ≤ a) : f (monoFix f ha) ≤ monoFix f ha := by sorry
