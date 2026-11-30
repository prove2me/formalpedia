-- Prove2me | Theorems.hex_65.hex_05.Thm_NUS_count_pair_apply
-- name    : NUS.count_pair_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:17:56.183648+00:00
-- url     : https://prove2.me/theorems/6505646d-d6aa-4e38-a24d-5543a5c1572c
-- title:
--   NUS: count pair apply
-- statement:
--   The NUS construction uses the count pair apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L178-L188
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L178-L188

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.count_pair_apply {V : Type*} [DecidableEq V] (a b v : V) :
    (({a, b} : Multiset V).count v : ℤ) =
      (Pi.single a (1 : ℤ) : V → ℤ) v + (Pi.single b (1 : ℤ) : V → ℤ) v := by sorry
