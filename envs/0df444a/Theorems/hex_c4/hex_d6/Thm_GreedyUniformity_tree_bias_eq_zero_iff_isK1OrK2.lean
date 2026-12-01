-- Prove2me | Theorems.hex_c4.hex_d6.Thm_GreedyUniformity_tree_bias_eq_zero_iff_isK1OrK2
-- name    : GreedyUniformity.tree_bias_eq_zero_iff_isK1OrK2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:02:57.687337+00:00
-- url     : https://prove2.me/theorems/c4d605a6-386c-51f2-bd23-f2219ba201d5
-- title:
--   Greedy Uniformity: tree bias eq zero iff is K1 Or K2
-- statement:
--   Frozen Theorem A in graph-isomorphism form, stated as zero bias.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L165-L169
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L165-L169

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_bias_eq_zero_iff_isK1OrK2
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    bias G = 0 ↔ IsK1OrK2 G := by sorry
