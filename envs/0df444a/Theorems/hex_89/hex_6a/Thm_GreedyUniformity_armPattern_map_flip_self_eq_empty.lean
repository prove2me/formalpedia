-- Prove2me | Theorems.hex_89.hex_6a.Thm_GreedyUniformity_armPattern_map_flip_self_eq_empty
-- name    : GreedyUniformity.armPattern_map_flip_self_eq_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:56.505294+00:00
-- url     : https://prove2.me/theorems/896a2a4c-4dff-5914-a31d-7c28b2804b2c
-- title:
--   Greedy Uniformity: arm Pattern map flip self eq empty
-- statement:
--   The Greedy Uniformity construction uses the arm Pattern map flip self eq empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L197-L205
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L197-L205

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

theorem GreedyUniformity.armPattern_map_flip_self_eq_empty
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (hpat : mixedSpiderArmPattern order = S) :
    mixedSpiderArmPattern
        (order.map (mixedSpiderArmFlip (l := l) S)) = ∅ := by sorry
