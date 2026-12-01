-- Prove2me | Theorems.hex_56.hex_bb.Thm_GreedyUniformity_precedes_mem_right
-- name    : GreedyUniformity.precedes_mem_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:56.83385+00:00
-- url     : https://prove2.me/theorems/56bbeba6-1f09-5910-b1e5-dd1e78cea304
-- title:
--   Greedy Uniformity: precedes mem right
-- statement:
--   The Greedy Uniformity construction uses the precedes mem right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L34-L37
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L34-L37

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.precedes_mem_right {l : List V} {u v : V}
    (h : Precedes l u v) : v ∈ l := by sorry
