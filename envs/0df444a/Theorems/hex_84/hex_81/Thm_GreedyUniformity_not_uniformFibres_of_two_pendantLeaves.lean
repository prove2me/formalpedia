-- Prove2me | Theorems.hex_84.hex_81.Thm_GreedyUniformity_not_uniformFibres_of_two_pendantLeaves
-- name    : GreedyUniformity.not_uniformFibres_of_two_pendantLeaves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:09.494179+00:00
-- url     : https://prove2.me/theorems/84816312-2302-545d-a3aa-a4cb7a0fabc3
-- title:
--   Greedy Uniformity: not uniform Fibres of two pendant Leaves
-- statement:
--   The Greedy Uniformity construction uses the not uniform Fibres of two pendant Leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L152-L170
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L152-L170

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.not_uniformFibres_of_two_pendantLeaves
    {y z x₁ x₂ : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z)
    (hxne : x₁ ≠ x₂) :
    ¬ UniformFibres G := by sorry
