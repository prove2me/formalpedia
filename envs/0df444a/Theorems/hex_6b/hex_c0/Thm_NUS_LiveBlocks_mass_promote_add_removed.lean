-- Prove2me | Theorems.hex_6b.hex_c0.Thm_NUS_LiveBlocks_mass_promote_add_removed
-- name    : NUS.LiveBlocks.mass_promote_add_removed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:11.574688+00:00
-- url     : https://prove2.me/theorems/6bc02362-e861-4ab0-b627-fec3ec8f18a2
-- title:
--   Live Blocks: mass promote add removed
-- statement:
--   The Live Blocks construction uses the mass promote add removed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L839-L876
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L839-L876

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.LiveBlocks.mass_promote_add_removed {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (T : Finset V) :
    (B.promote T).mass + ∑ v ∈ T, (B.block v).card = B.mass := by sorry
