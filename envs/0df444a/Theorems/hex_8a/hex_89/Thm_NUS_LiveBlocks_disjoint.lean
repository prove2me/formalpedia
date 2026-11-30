-- Prove2me | Theorems.hex_8a.hex_89.Thm_NUS_LiveBlocks_disjoint
-- name    : NUS.LiveBlocks.disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:18:44.405155+00:00
-- url     : https://prove2.me/theorems/8a89966c-a965-4ab7-a713-eb9fd177c8fb
-- title:
--   Live Blocks: disjoint
-- statement:
--   The Live Blocks construction uses the disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L475-L481
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L475-L481

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.LiveBlocks.disjoint {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} (hij : i ≠ j) : Disjoint (B.block i) (B.block j) := by sorry
