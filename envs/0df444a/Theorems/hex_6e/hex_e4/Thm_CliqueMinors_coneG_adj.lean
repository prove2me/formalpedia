-- Prove2me | Theorems.hex_6e.hex_e4.Thm_CliqueMinors_coneG_adj
-- name    : CliqueMinors.coneG_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T19:33:16.582638+00:00
-- url     : https://prove2.me/theorems/6ee4f070-f092-473e-bbcf-417a302ba79b
-- title:
--   Clique Minors: cone G adj
-- statement:
--   The Clique Minors construction uses the cone G adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/hadwiger-mader/blob/a1ffd32233475c21ad474b2f80d57614911df9b0/CliqueMinorsLib/GraphOps.lean#L56-L58
-- source:
--   https://github.com/jtraverso/hadwiger-mader/blob/a1ffd32233475c21ad474b2f80d57614911df9b0/CliqueMinorsLib/GraphOps.lean#L56-L58

module
public import Mathlib
public import Definitions.hex_41.hex_84.Def_CliqueMinorsLib_GraphOps
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open CliqueMinors
variable {V : Type*}
open scoped Classical
variable [Fintype V]
omit [Fintype V]

theorem CliqueMinors.coneG_adj {G : SimpleGraph V} {x a b : V} :
    (coneG G x).Adj a b ↔ G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by sorry
