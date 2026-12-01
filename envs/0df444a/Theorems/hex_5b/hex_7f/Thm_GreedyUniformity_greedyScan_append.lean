-- Prove2me | Theorems.hex_5b.hex_7f.Thm_GreedyUniformity_greedyScan_append
-- name    : GreedyUniformity.greedyScan_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:03.382027+00:00
-- url     : https://prove2.me/theorems/5b7fa5f9-81a0-504c-9707-bbf05ea7ccb0
-- title:
--   Greedy Uniformity: greedy Scan append
-- statement:
--   The Greedy Uniformity construction uses the greedy Scan append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L78-L84
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L78-L84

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

theorem GreedyUniformity.greedyScan_append (I : Finset V) (a b : List V) :
    greedyScan G I (a ++ b) = greedyScan G (greedyScan G I a) b := by sorry
