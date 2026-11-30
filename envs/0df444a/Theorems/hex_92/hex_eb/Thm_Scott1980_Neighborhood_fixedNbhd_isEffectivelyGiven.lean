-- Prove2me | Theorems.hex_92.hex_eb.Thm_Scott1980_Neighborhood_fixedNbhd_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.fixedNbhd_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:01:57.066197+00:00
-- url     : https://prove2.me/theorems/92ebab4f-dd5a-5c95-a6f5-ae130003c5f5
-- title:
--   Neighborhood: fixed Nbhd is Effectively Given
-- statement:
--   **Theorem 8.8(c), Part 6 of 6 — final assembly.** A computable approximable self-map `a` of an
--   effectively given `V` (via `P`) makes `fixedNbhd a` effectively given: package Parts 1–5's `D_X`/
--   `D_inter` enumeration, instantiated at concrete witnesses `qChar` (Part 1) and `cons` (`P`'s own
--   `cons_computable`), into a `ComputablePresentation (fixedNbhd a)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88m.lean#L71-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88m.lean#L71-L93

import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.fixedNbhd_isEffectivelyGiven {P : ComputablePresentation V} {a : ApproximableMap V V}
    (hcomp : IsComputableMap P P a) : (fixedNbhd a).IsEffectivelyGiven := by sorry
