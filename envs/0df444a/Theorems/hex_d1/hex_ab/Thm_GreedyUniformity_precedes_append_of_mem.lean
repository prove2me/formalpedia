-- Prove2me | Theorems.hex_d1.hex_ab.Thm_GreedyUniformity_precedes_append_of_mem
-- name    : GreedyUniformity.precedes_append_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:02.983874+00:00
-- url     : https://prove2.me/theorems/d1abc851-78b2-5508-8df8-dd3c366965e3
-- title:
--   Greedy Uniformity: precedes append of mem
-- statement:
--   The Greedy Uniformity construction uses the precedes append of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L58-L64
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L58-L64

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.precedes_append_of_mem {a b : List V} {u v : V}
    (hu : u ∈ a) (hv : v ∈ b) :
    Precedes (a ++ b) u v := by sorry
