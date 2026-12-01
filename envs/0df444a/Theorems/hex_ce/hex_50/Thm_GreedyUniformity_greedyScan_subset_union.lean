-- Prove2me | Theorems.hex_ce.hex_50.Thm_GreedyUniformity_greedyScan_subset_union
-- name    : GreedyUniformity.greedyScan_subset_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:21.905865+00:00
-- url     : https://prove2.me/theorems/ce504765-eb21-509d-869d-6bd8055c049e
-- title:
--   Greedy Uniformity: greedy Scan subset union
-- statement:
--   The Greedy Uniformity construction uses the greedy Scan subset union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L86-L100
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L86-L100

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyScan_subset_union (I : Finset V) (l : List V) :
    greedyScan G I l ⊆ I ∪ l.toFinset := by sorry
