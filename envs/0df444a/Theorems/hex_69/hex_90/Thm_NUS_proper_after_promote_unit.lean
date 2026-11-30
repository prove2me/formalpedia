-- Prove2me | Theorems.hex_69.hex_90.Thm_NUS_proper_after_promote_unit
-- name    : NUS.proper_after_promote_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:22:49.139537+00:00
-- url     : https://prove2.me/theorems/699024d9-d1f4-555b-a745-5b4cebf762a4
-- title:
--   NUS: proper after promote unit
-- statement:
--   A hit proper configuration likewise leaves a unit row: its distinguished label
--   and at least one member of its two-element type enter the core, leaving either
--   `x_i` or `x_i-x_a`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L355-L415
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L355-L415

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.proper_after_promote_unit {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} {ν : Multiset V} (h : IsProperDeparture i j ν)
    (T : Finset V) (hiT : i ∉ T) (hjT : j ∈ T)
    (hhit : ∃ u ∈ T, u ∈ ν) :
    IsUnitRelation (fun v : {v : V // v ∉ T} => departingLive i j ν v.1) := by sorry
