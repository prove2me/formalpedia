-- Prove2me | Theorems.hex_73.hex_3c.Thm_Scott1980_Neighborhood_diagFixed_iff_fixedNbhd_mem
-- name    : Scott1980.Neighborhood.diagFixed_iff_fixedNbhd_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:22.195252+00:00
-- url     : https://prove2.me/theorems/733c44e2-ab83-5334-8a99-956c231e4c73
-- title:
--   Neighborhood: diag Fixed iff fixed Nbhd mem
-- statement:
--   `DiagFixed P a n` is exactly `(fixedNbhd a).mem (P.X n)`, since `P.X n` is always already a
--   `V`-neighbourhood (`P.mem_X`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean#L65-L67
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean#L65-L67

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.diagFixed_iff_fixedNbhd_mem (P : ComputablePresentation V) (a : ApproximableMap V V)
    (n : ℕ) : DiagFixed P a n ↔ (fixedNbhd a).mem (P.X n) := by sorry
