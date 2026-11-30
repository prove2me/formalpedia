-- Prove2me | Theorems.hex_6f.hex_d1.Thm_NUS_LiveBlocks_mass_le
-- name    : NUS.LiveBlocks.mass_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:17.809054+00:00
-- url     : https://prove2.me/theorems/6fd14f11-8016-4830-a149-72dab821af61
-- title:
--   Live Blocks: mass le
-- statement:
--   The Live Blocks construction uses the mass le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L483-L492
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L483-L492

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.LiveBlocks.mass_le {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (B : LiveBlocks n V) : B.mass ≤ n := by sorry
