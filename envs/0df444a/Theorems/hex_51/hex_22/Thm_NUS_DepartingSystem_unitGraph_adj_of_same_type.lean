-- Prove2me | Theorems.hex_51.hex_22.Thm_NUS_DepartingSystem_unitGraph_adj_of_same_type
-- name    : NUS.DepartingSystem.unitGraph_adj_of_same_type
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:51.759494+00:00
-- url     : https://prove2.me/theorems/51229702-63c3-5da5-88f5-fccfab0b9ea1
-- title:
--   Departing System: unit Graph adj of same type
-- statement:
--   The proper-type star construction gives a concrete edge between any two
--   distinct labels of the same type, witnessed by the difference of their collision
--   rows and carrying the `8M` bound from the paper.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2536-L2548
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2536-L2548

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.unitGraph_adj_of_same_type {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (e e' : OrderedDistinct V)
    (hanchor : e.1.1 = e'.1.1) (htype : D.liveType e = D.liveType e')
    (hlabel : e.1.2 ≠ e'.1.2) :
    (st.unitGraph (8 * M)).Adj (some e.1.2) (some e'.1.2) := by sorry
