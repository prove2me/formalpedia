-- Prove2me | Theorems.hex_94.hex_d8.Thm_ErdosPosa_dist_lt_of_mem_support
-- name    : ErdosPosa.dist_lt_of_mem_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T21:21:25.120211+00:00
-- url     : https://prove2.me/theorems/94d8121c-e150-5fad-843d-abca4359b044
-- title:
--   Erdos Posa: dist lt of mem support
-- statement:
--   The Erdos Posa construction uses the dist lt of mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos-posa-cycles/blob/67bfea6b3893ffdf57e76cd83c9c3538647bdec8/ErdosPosaLib/EPMoore.lean#L26-L31
-- source:
--   https://github.com/jtraverso/erdos-posa-cycles/blob/67bfea6b3893ffdf57e76cd83c9c3538647bdec8/ErdosPosaLib/EPMoore.lean#L26-L31

module
public import Mathlib
public import Definitions.hex_5d.hex_5c.Def_ErdosPosaLib_EPCyc
public import Definitions.hex_d4.hex_af.Def_ErdosPosaLib_EPMoore
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open ErdosPosa
variable {V : Type*} {H : SimpleGraph V}

theorem ErdosPosa.dist_lt_of_mem_support {v x y : V} (q : H.Walk v x) (hq : q.length = H.dist v x)
    (hy : y ∈ q.support) (hyx : y ≠ x) : H.dist v y < H.dist v x := by sorry
