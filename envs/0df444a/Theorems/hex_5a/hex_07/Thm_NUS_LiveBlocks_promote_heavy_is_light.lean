-- Prove2me | Theorems.hex_5a.hex_07.Thm_NUS_LiveBlocks_promote_heavy_is_light
-- name    : NUS.LiveBlocks.promote_heavy_is_light
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:12.309938+00:00
-- url     : https://prove2.me/theorems/5a07e47f-801f-55e4-9baa-2316782bda6e
-- title:
--   Live Blocks: promote heavy is light
-- statement:
--   The Live Blocks construction uses the promote heavy is light property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L803-L808
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L803-L808

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.LiveBlocks.promote_heavy_is_light {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (L : ℕ)
    (v : {v : V // v ∉ B.heavy L}) : ((B.promote (B.heavy L)).block v).card < L := by sorry
