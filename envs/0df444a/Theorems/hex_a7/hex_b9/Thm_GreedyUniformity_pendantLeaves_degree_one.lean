-- Prove2me | Theorems.hex_a7.hex_b9.Thm_GreedyUniformity_pendantLeaves_degree_one
-- name    : GreedyUniformity.pendantLeaves_degree_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:34.143435+00:00
-- url     : https://prove2.me/theorems/a7b9bb5f-7896-5d5b-ac4d-1c38a7cc9822
-- title:
--   Greedy Uniformity: pendant Leaves degree one
-- statement:
--   The Greedy Uniformity construction uses the pendant Leaves degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L75-L80
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L75-L80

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

theorem GreedyUniformity.pendantLeaves_degree_one {y z w : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hw : w ∈ pendantLeaves G y z) :
    G.degree w = 1 := by sorry
