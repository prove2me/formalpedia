-- Prove2me | Theorems.hex_8d.hex_a5.Thm_NUS_departingLive_unit_of_mem_right
-- name    : NUS.departingLive_unit_of_mem_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:06.830405+00:00
-- url     : https://prove2.me/theorems/8da5806b-0414-482c-b1f8-c7b7ceb85894
-- title:
--   NUS: departing Live unit of mem right
-- statement:
--   If the outgoing live multiset contains the second endpoint, cancellation makes
--   the departing row a unit relation.  This is the `direct` case in Section 4.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L198-L232
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L198-L232

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_unit_of_mem_right {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hcard : ν.card ≤ 2) (hmem : j ∈ ν)
    (hne : ν ≠ {i, j}) : IsUnitRelation (departingLive i j ν) := by sorry
