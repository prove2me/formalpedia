-- Prove2me | Theorems.hex_69.hex_29.Thm_GreedyUniformity_mem_image_map_swap_iff
-- name    : GreedyUniformity.mem_image_map_swap_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:05.74884+00:00
-- url     : https://prove2.me/theorems/69295183-8124-5e56-af0c-e5325ff6d9c6
-- title:
--   Greedy Uniformity: mem image map swap iff
-- statement:
--   The Greedy Uniformity construction uses the mem image map swap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L243-L255
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L243-L255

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

theorem GreedyUniformity.mem_image_map_swap_iff (x y : V) (s : Finset (List V)) (l : List V) :
    l ∈ s.image (fun q => q.map (Equiv.swap x y)) ↔
      l.map (Equiv.swap x y) ∈ s := by sorry
