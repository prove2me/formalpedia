-- Prove2me | Theorems.hex_92.hex_ae.Thm_NUS_departingLive_anchor_of_not_mem
-- name    : NUS.departingLive_anchor_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:20:34.630439+00:00
-- url     : https://prove2.me/theorems/92aec896-d746-464b-b12e-f52830d8d424
-- title:
--   NUS: departing Live anchor of not mem
-- statement:
--   The NUS construction uses the departing Live anchor of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L292-L295
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L292-L295

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_anchor_of_not_mem {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hij : i ≠ j) (hi : i ∉ ν) :
    departingLive i j ν i = 1 := by sorry
