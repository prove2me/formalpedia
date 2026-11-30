-- Prove2me | Theorems.hex_63.hex_ae.Thm_NUS_departingLive_sub_same_type
-- name    : NUS.departingLive_sub_same_type
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:14.124688+00:00
-- url     : https://prove2.me/theorems/63aebdff-743b-43be-9f5c-823916204846
-- title:
--   NUS: departing Live sub same type
-- statement:
--   Subtracting two proper rows of the same type cancels both the anchor and the type,
--   leaving the unit difference between their labels.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L299-L305
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L299-L305

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_sub_same_type {V : Type*} [DecidableEq V]
    (i j j' : V) (ν : Multiset V) :
    departingLive i j ν - departingLive i j' ν =
      Pi.single j 1 - Pi.single j' 1 := by sorry
