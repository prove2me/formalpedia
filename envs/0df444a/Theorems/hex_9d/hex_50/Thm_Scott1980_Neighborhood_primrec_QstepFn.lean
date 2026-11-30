-- Prove2me | Theorems.hex_9d.hex_50.Thm_Scott1980_Neighborhood_primrec_QstepFn
-- name    : Scott1980.Neighborhood.primrec_QstepFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:19.143803+00:00
-- url     : https://prove2.me/theorems/9d507151-7b6c-4fc9-9627-5de62cdc911a
-- title:
--   Neighborhood: primrec Qstep Fn
-- statement:
--   The Neighborhood construction uses the primrec Qstep Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L825-L830
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L825-L830

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.primrec_QstepFn {r : ℕ → ℕ} (hr : Nat.Primrec r) : Nat.Primrec (QstepFn r) := by sorry
