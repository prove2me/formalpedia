-- Prove2me | Theorems.hex_75.hex_92.Thm_GreedyUniformity_greedyScan_independent
-- name    : GreedyUniformity.greedyScan_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:40.807338+00:00
-- url     : https://prove2.me/theorems/75921ad7-8566-5ff4-b3da-9e10ec76d8bc
-- title:
--   Greedy Uniformity: greedy Scan independent
-- statement:
--   The Greedy Uniformity construction uses the greedy Scan independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L48-L53
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L48-L53

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyScan_independent {I : Finset V} (l : List V)
    (hI : IsIndependent G I) : IsIndependent G (greedyScan G I l) := by sorry
