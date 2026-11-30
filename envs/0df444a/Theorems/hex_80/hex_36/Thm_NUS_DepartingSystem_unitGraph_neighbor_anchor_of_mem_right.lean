-- Prove2me | Theorems.hex_80.hex_36.Thm_NUS_DepartingSystem_unitGraph_neighbor_anchor_of_mem_right
-- name    : NUS.DepartingSystem.unitGraph_neighbor_anchor_of_mem_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:28.309804+00:00
-- url     : https://prove2.me/theorems/80361a4d-3aa0-45a4-8618-c3fd956a6739
-- title:
--   Departing System: unit Graph neighbor anchor of mem right
-- statement:
--   Immediate cancellation at the label gives a bounded unit edge incident with the
--   anchor.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2289-L2304
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2289-L2304

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.unitGraph_neighbor_anchor_of_mem_right {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.2 ∈ D.liveType e) :
    ∃ y, (st.unitGraph (8 * M)).Adj (some e.1.1) y := by sorry
