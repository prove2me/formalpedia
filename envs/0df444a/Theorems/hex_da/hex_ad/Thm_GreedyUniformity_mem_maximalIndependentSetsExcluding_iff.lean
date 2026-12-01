-- Prove2me | Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
-- name    : GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:49.03607+00:00
-- url     : https://prove2.me/theorems/daadef21-057a-5515-a1d2-78771b1ba0f1
-- title:
--   Greedy Uniformity: mem maximal Independent Sets Excluding iff
-- statement:
--   The Greedy Uniformity construction uses the mem maximal Independent Sets Excluding iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L40-L44
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L40-L44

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

theorem GreedyUniformity.mem_maximalIndependentSetsExcluding_iff {y : V} {I : Finset V} :
    I ∈ maximalIndependentSetsExcluding G y ↔
      IsMaximalIndependent G I ∧ y ∉ I := by sorry
