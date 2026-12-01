-- Prove2me | Theorems.hex_b9.hex_81.Thm_GreedyUniformity_mem_mixedSpiderOrientationOrders_iff
-- name    : GreedyUniformity.mem_mixedSpiderOrientationOrders_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:26.860697+00:00
-- url     : https://prove2.me/theorems/b981bb31-2d5b-5053-b15c-e0c500324afc
-- title:
--   Greedy Uniformity: mem mixed Spider Orientation Orders iff
-- statement:
--   The Greedy Uniformity construction uses the mem mixed Spider Orientation Orders iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L190-L195
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L190-L195

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}

theorem GreedyUniformity.mem_mixedSpiderOrientationOrders_iff
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)} :
    order ∈ mixedSpiderOrientationOrders (l := l) S ↔
      IsVertexOrder order ∧ mixedSpiderArmPattern order = S := by sorry
