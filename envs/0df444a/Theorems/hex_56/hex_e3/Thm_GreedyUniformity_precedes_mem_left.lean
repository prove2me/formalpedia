-- Prove2me | Theorems.hex_56.hex_e3.Thm_GreedyUniformity_precedes_mem_left
-- name    : GreedyUniformity.precedes_mem_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:02.341481+00:00
-- url     : https://prove2.me/theorems/56e39da8-dc23-5ce0-83cb-c755fda22fbc
-- title:
--   Greedy Uniformity: precedes mem left
-- statement:
--   The Greedy Uniformity construction uses the precedes mem left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L29-L32
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L29-L32

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.precedes_mem_left {l : List V} {u v : V}
    (h : Precedes l u v) : u ∈ l := by sorry
