-- Prove2me | Theorems.hex_83.hex_76.Thm_GreedyUniformity_greedyScan_mem_or_adj
-- name    : GreedyUniformity.greedyScan_mem_or_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:40.616939+00:00
-- url     : https://prove2.me/theorems/8376c725-fc62-5bff-ba51-2d4559445312
-- title:
--   Greedy Uniformity: greedy Scan mem or adj
-- statement:
--   The Greedy Uniformity construction uses the greedy Scan mem or adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L55-L73
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L55-L73

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyScan_mem_or_adj (I : Finset V) (l : List V) {w : V}
    (hw : w ∈ l) :
    w ∈ greedyScan G I l ∨ ∃ u ∈ greedyScan G I l, G.Adj u w := by sorry
