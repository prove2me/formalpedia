-- Prove2me | Theorems.hex_78.hex_c8.Thm_GreedyUniformity_not_uniformFibres_of_one_pendantLeaf
-- name    : GreedyUniformity.not_uniformFibres_of_one_pendantLeaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:41.058145+00:00
-- url     : https://prove2.me/theorems/78c8d641-3751-5885-bfe0-630a7d5df562
-- title:
--   Greedy Uniformity: not uniform Fibres of one pendant Leaf
-- statement:
--   The Greedy Uniformity construction uses the not uniform Fibres of one pendant Leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L580-L614
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L580-L614

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.not_uniformFibres_of_one_pendantLeaf
    {y z x : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1) :
    ¬ UniformFibres G := by sorry
