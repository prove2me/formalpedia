-- Prove2me | Theorems.hex_95.hex_21.Thm_GreedyUniformity_mem_pendantR_iff
-- name    : GreedyUniformity.mem_pendantR_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:00.033811+00:00
-- url     : https://prove2.me/theorems/9521477d-9d06-594b-963a-fc460a0113ff
-- title:
--   Greedy Uniformity: mem pendant R iff
-- statement:
--   The Greedy Uniformity construction uses the mem pendant R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L50-L52
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L50-L52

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

theorem GreedyUniformity.mem_pendantR_iff {y z w : V} :
    w ∈ pendantR G y z ↔ w ≠ y ∧ w ∉ pendantLeaves G y z := by sorry
