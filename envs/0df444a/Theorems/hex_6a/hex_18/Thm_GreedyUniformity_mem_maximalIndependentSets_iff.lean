-- Prove2me | Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
-- name    : GreedyUniformity.mem_maximalIndependentSets_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:02.391168+00:00
-- url     : https://prove2.me/theorems/6a185a1d-8f76-5416-a8eb-5325524d435a
-- title:
--   Greedy Uniformity: mem maximal Independent Sets iff
-- statement:
--   The Greedy Uniformity construction uses the mem maximal Independent Sets iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L266-L270
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L266-L270

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.mem_maximalIndependentSets_iff (G : SimpleGraph V)
    {I : Finset V} :
    I ∈ maximalIndependentSets G ↔ IsMaximalIndependent G I := by sorry
