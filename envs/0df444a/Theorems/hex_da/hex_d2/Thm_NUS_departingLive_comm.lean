-- Prove2me | Theorems.hex_da.hex_d2.Thm_NUS_departingLive_comm
-- name    : NUS.departingLive_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:42.663277+00:00
-- url     : https://prove2.me/theorems/dad2ad39-5ce4-5ae2-a958-00461e05cb99
-- title:
--   NUS: departing Live comm
-- statement:
--   The NUS construction uses the departing Live comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L234-L238
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L234-L238

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_comm {V : Type*} [DecidableEq V] (i j : V) (ν : Multiset V) :
    departingLive i j ν = departingLive j i ν := by sorry
