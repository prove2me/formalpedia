-- Prove2me | Theorems.hex_63.hex_43.Thm_GreedyUniformity_mem_firstInFinsetOrders_iff
-- name    : GreedyUniformity.mem_firstInFinsetOrders_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:36.277519+00:00
-- url     : https://prove2.me/theorems/6343905d-e670-53ed-8ddd-4a58594809d5
-- title:
--   Greedy Uniformity: mem first In Finset Orders iff
-- statement:
--   The Greedy Uniformity construction uses the mem first In Finset Orders iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L126-L131
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L126-L131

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

theorem GreedyUniformity.mem_firstInFinsetOrders_iff
    {R : Finset V} {hR : R.Nonempty} {a : V} {order : List V} :
    order ∈ firstInFinsetOrders R hR a ↔
      IsVertexOrder order ∧ firstInFinset R hR order = a := by sorry
