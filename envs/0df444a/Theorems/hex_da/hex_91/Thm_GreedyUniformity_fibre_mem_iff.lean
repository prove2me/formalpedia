-- Prove2me | Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff
-- name    : GreedyUniformity.fibre_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:56.391539+00:00
-- url     : https://prove2.me/theorems/da91fe54-d0c6-57fb-8c65-484fcad91cf2
-- title:
--   Greedy Uniformity: fibre mem iff
-- statement:
--   The Greedy Uniformity construction uses the fibre mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L111-L114
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L111-L114

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.fibre_mem_iff (G : SimpleGraph V) (I : Finset V) (l : List V) :
    l ∈ fibre G I ↔ IsVertexOrder l ∧ greedyOutput G l = I := by sorry
