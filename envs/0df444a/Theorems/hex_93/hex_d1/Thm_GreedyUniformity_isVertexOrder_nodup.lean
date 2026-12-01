-- Prove2me | Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
-- name    : GreedyUniformity.isVertexOrder_nodup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:02.434935+00:00
-- url     : https://prove2.me/theorems/93d1475c-57df-51b6-98e0-0ad3d73fe87c
-- title:
--   Greedy Uniformity: is Vertex Order nodup
-- statement:
--   The Greedy Uniformity construction uses the is Vertex Order nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L13-L14
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L13-L14

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.isVertexOrder_nodup {l : List V} (hl : IsVertexOrder l) : l.Nodup := by sorry
