-- Prove2me | Theorems.hex_9f.hex_4d.Thm_GreedyUniformity_precedes_map_equiv
-- name    : GreedyUniformity.precedes_map_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:58:50.18915+00:00
-- url     : https://prove2.me/theorems/9f4df2e6-3a0d-5b78-9c03-d05a491ef1dd
-- title:
--   Greedy Uniformity: precedes map equiv
-- statement:
--   The Greedy Uniformity construction uses the precedes map equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L13-L18
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L13-L18

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.precedes_map_equiv (σ : Equiv.Perm V) {l : List V} {u v : V}
    (h : Precedes l u v) :
    Precedes (l.map σ) (σ u) (σ v) := by sorry
