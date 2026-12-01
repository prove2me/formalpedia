-- Prove2me | Theorems.hex_cd.hex_48.Thm_GreedyUniformity_degree_one_adj_unique
-- name    : GreedyUniformity.degree_one_adj_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:33.478779+00:00
-- url     : https://prove2.me/theorems/cd48169c-2a88-58eb-b09e-b93cce1531e4
-- title:
--   Greedy Uniformity: degree one adj unique
-- statement:
--   The Greedy Uniformity construction uses the degree one adj unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L68-L73
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L68-L73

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

theorem GreedyUniformity.degree_one_adj_unique {w y t : V}
    (hdeg : G.degree w = 1) (hwy : G.Adj w y) (hwt : G.Adj w t) :
    t = y := by sorry
