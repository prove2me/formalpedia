-- Prove2me | Theorems.hex_bb.hex_2f.Thm_NUS_DepartingSystem_unitGraph_neighbor_label_of_mem_left
-- name    : NUS.DepartingSystem.unitGraph_neighbor_label_of_mem_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:29.784911+00:00
-- url     : https://prove2.me/theorems/bb2f7d30-a305-445f-8264-4cbb40ed7ac5
-- title:
--   Departing System: unit Graph neighbor label of mem left
-- statement:
--   Immediate cancellation at the anchor gives a bounded unit edge incident with the
--   label.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2308-L2323
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2308-L2323

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.unitGraph_neighbor_label_of_mem_left {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.1 ∈ D.liveType e) :
    ∃ y, (st.unitGraph (8 * M)).Adj (some e.1.2) y := by sorry
