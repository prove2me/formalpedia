-- Prove2me | Theorems.hex_93.hex_5a.Thm_GreedyUniformity_firstInFinset_map_swap
-- name    : GreedyUniformity.firstInFinset_map_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:31.429728+00:00
-- url     : https://prove2.me/theorems/935a7f9e-d0a8-5ae5-b799-23bd769cadc8
-- title:
--   Greedy Uniformity: first In Finset map swap
-- statement:
--   The Greedy Uniformity construction uses the first In Finset map swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L133-L159
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L133-L159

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

theorem GreedyUniformity.firstInFinset_map_swap
    {R : Finset V} (hR : R.Nonempty)
    {a b : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    {order : List V} (horder : IsVertexOrder order)
    (hfirst : firstInFinset R hR order = a) :
    firstInFinset R hR (order.map (Equiv.swap a b)) = b := by sorry
