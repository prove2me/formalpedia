-- Prove2me | Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff
-- name    : GreedyUniformity.mem_pendantF_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:15.195663+00:00
-- url     : https://prove2.me/theorems/6d7ca973-9bc1-5def-ab03-8c15fa27049c
-- title:
--   Greedy Uniformity: mem pendant F iff
-- statement:
--   The Greedy Uniformity construction uses the mem pendant F iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L54-L57
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L54-L57

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.mem_pendantF_iff {y z w : V} :
    w ∈ pendantF G y z ↔
      w ≠ z ∧ w ≠ y ∧ w ∉ pendantLeaves G y z := by sorry
