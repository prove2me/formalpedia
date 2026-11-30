-- Prove2me | Theorems.hex_7e.hex_02.Thm_NUS_proper_support_avoids_label
-- name    : NUS.proper_support_avoids_label
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:37:36.46441+00:00
-- url     : https://prove2.me/theorems/7e02ea52-ed5c-4e92-8973-fe36250a99a0
-- title:
--   NUS: proper support avoids label
-- statement:
--   The NUS construction uses the proper support avoids label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L431-L433
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L431-L433

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.proper_support_avoids_label {V : Type*} [DecidableEq V] {i j : V} {ν : Multiset V}
    (h : IsProperDeparture i j ν) : j ∉ ν.toFinset := by sorry
