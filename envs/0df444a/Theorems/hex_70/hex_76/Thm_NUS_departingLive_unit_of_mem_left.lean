-- Prove2me | Theorems.hex_70.hex_76.Thm_NUS_departingLive_unit_of_mem_left
-- name    : NUS.departingLive_unit_of_mem_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:20:31.149273+00:00
-- url     : https://prove2.me/theorems/70761684-fbd2-41ef-823a-7c9bf7e7f213
-- title:
--   NUS: departing Live unit of mem left
-- statement:
--   The symmetric immediate-cancellation case.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L241-L249
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L241-L249

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_unit_of_mem_left {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hcard : ν.card ≤ 2) (hmem : i ∈ ν)
    (hne : ν ≠ {i, j}) : IsUnitRelation (departingLive i j ν) := by sorry
