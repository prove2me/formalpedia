-- Prove2me | Theorems.hex_bb.hex_36.Thm_NUS_DepartingSystem_row_sub_mem_colLat
-- name    : NUS.DepartingSystem.row_sub_mem_colLat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:55.28361+00:00
-- url     : https://prove2.me/theorems/bb3661b0-4654-48b5-b1c4-486e17910e12
-- title:
--   Departing System: row sub mem col Lat
-- statement:
--   The Departing System construction uses the row sub mem col Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1764-L1767
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1764-L1767

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.DepartingSystem.row_sub_mem_colLat (D : DepartingSystem P B)
    (e e' : OrderedDistinct V) :
    D.row e - D.row e' ∈ S.colLat P := by sorry
