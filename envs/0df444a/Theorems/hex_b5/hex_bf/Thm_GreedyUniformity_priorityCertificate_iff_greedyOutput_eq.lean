-- Prove2me | Theorems.hex_b5.hex_bf.Thm_GreedyUniformity_priorityCertificate_iff_greedyOutput_eq
-- name    : GreedyUniformity.priorityCertificate_iff_greedyOutput_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:51:01.055222+00:00
-- url     : https://prove2.me/theorems/b5bf5b02-5a5a-5e88-b72b-b910ac2490be
-- title:
--   Greedy Uniformity: priority Certificate iff greedy Output eq
-- statement:
--   The Greedy Uniformity construction uses the priority Certificate iff greedy Output eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L219-L225
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L219-L225

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.priorityCertificate_iff_greedyOutput_eq (G : SimpleGraph V)
    {I : Finset V} {l : List V} (hl : IsVertexOrder l) :
    PriorityCertificate G I l ↔ greedyOutput G l = I := by sorry
