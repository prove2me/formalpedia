-- Prove2me | Theorems.hex_87.hex_11.Thm_NUS_liveLabels_mk
-- name    : NUS.liveLabels_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:18:39.141476+00:00
-- url     : https://prove2.me/theorems/871182a6-0199-4dc3-983f-652050ec9d4d
-- title:
--   NUS: live Labels mk
-- statement:
--   The NUS construction uses the live Labels mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L500-L501
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L500-L501

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.liveLabels_mk {n : ℕ} {V : Type*} (B : LiveBlocks n V) (a b : Fin n) :
    liveLabels B s(a, b) = (B.owner a).toList + (B.owner b).toList := by sorry
