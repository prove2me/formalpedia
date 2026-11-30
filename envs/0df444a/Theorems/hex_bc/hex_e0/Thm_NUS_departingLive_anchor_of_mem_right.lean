-- Prove2me | Theorems.hex_bc.hex_e0.Thm_NUS_departingLive_anchor_of_mem_right
-- name    : NUS.departingLive_anchor_of_mem_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:18:58.472754+00:00
-- url     : https://prove2.me/theorems/bce0fbc6-bb97-4753-89b5-1d613099fa95
-- title:
--   NUS: departing Live anchor of mem right
-- statement:
--   In the direct-cancellation case the surviving anchor coefficient is exactly one.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L252-L280
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L252-L280

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_anchor_of_mem_right {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hij : i ≠ j) (hcard : ν.card ≤ 2)
    (hmem : j ∈ ν) (hne : ν ≠ {i, j}) : departingLive i j ν i = 1 := by sorry
