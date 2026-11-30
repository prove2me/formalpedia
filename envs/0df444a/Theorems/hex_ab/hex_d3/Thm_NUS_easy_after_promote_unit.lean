-- Prove2me | Theorems.hex_ab.hex_d3.Thm_NUS_easy_after_promote_unit
-- name    : NUS.easy_after_promote_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:18.492281+00:00
-- url     : https://prove2.me/theorems/abd376c6-e2e3-4299-b190-a557555fbf00
-- title:
--   NUS: easy after promote unit
-- statement:
--   Sampling the label of an easy departure turns its surviving live part into a
--   unit relation.  The outgoing multiset has size at most one, so it either disappears
--   into the promoted core or supplies the other endpoint of a live edge.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L316-L350
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L316-L350

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.easy_after_promote_unit {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} {ν : Multiset V} (h : IsEasyDeparture i j ν)
    (T : Finset V) (hiT : i ∉ T) (hjT : j ∈ T) :
    IsUnitRelation (fun v : {v : V // v ∉ T} => departingLive i j ν v.1) := by sorry
