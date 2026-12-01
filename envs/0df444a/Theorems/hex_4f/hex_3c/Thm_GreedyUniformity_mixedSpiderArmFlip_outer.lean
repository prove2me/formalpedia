-- Prove2me | Theorems.hex_4f.hex_3c.Thm_GreedyUniformity_mixedSpiderArmFlip_outer
-- name    : GreedyUniformity.mixedSpiderArmFlip_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:25.430082+00:00
-- url     : https://prove2.me/theorems/4f3c507b-10d6-53f9-90b2-239305a8b78c
-- title:
--   Greedy Uniformity: mixed Spider Arm Flip outer
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Arm Flip outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L117-L120
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L117-L120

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

theorem GreedyUniformity.mixedSpiderArmFlip_outer
    (D : Finset (Fin k)) (i : Fin k) :
    mixedSpiderArmFlip (l := l) D (outer i) =
      if i ∈ D then inner i else outer i := by sorry
