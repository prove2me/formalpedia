-- Prove2me | Theorems.hex_7e.hex_f1.Thm_GreedyUniformity_firstInFinset_mem
-- name    : GreedyUniformity.firstInFinset_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:35.095456+00:00
-- url     : https://prove2.me/theorems/7ef13d80-672d-5b2d-b5ba-a03ec70e0217
-- title:
--   Greedy Uniformity: first In Finset mem
-- statement:
--   The Greedy Uniformity construction uses the first In Finset mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L20-L26
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L20-L26

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.firstInFinset_mem
    (R : Finset V) (hR : R.Nonempty) (order : List V) :
    firstInFinset R hR order ∈ R := by sorry
