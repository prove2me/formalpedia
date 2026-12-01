-- Prove2me | Theorems.hex_4e.hex_7d.Thm_GreedyUniformity_fibreCount_eq_zero_of_not_maximal
-- name    : GreedyUniformity.fibreCount_eq_zero_of_not_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:46:01.746055+00:00
-- url     : https://prove2.me/theorems/4e7dcefb-9bc2-5b5d-b0b2-92dbd504d880
-- title:
--   Greedy Uniformity: fibre Count eq zero of not maximal
-- statement:
--   The Greedy Uniformity construction uses the fibre Count eq zero of not maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L133-L135
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L133-L135

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.fibreCount_eq_zero_of_not_maximal (G : SimpleGraph V) {I : Finset V}
    (hI : ¬ IsMaximalIndependent G I) : fibreCount G I = 0 := by sorry
