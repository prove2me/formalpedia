-- Prove2me | Theorems.hex_9c.hex_9c.Thm_GreedyUniformity_maximalIndependentOn_erase_of_not_mem
-- name    : GreedyUniformity.maximalIndependentOn_erase_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:03.57216+00:00
-- url     : https://prove2.me/theorems/9c9ca95e-7480-5caa-99e9-b729ab65d20c
-- title:
--   Greedy Uniformity: maximal Independent On erase of not mem
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent On erase of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L86-L94
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L86-L94

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.maximalIndependentOn_erase_of_not_mem (G : SimpleGraph V)
    {S I : Finset V} {z : V}
    (hI : IsMaximalIndependentOn G S I) (hz : z ∉ I) :
    IsMaximalIndependentOn G (S.erase z) I := by sorry
