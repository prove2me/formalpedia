-- Prove2me | Theorems.hex_b5.hex_d6.Thm_Montgomery_ind_mem_insert
-- name    : Montgomery.ind_mem_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:19:05.655909+00:00
-- url     : https://prove2.me/theorems/b5d671b5-0c30-4fbd-b52d-1c60de974497
-- title:
--   Montgomery: ind mem insert
-- statement:
--   The Montgomery construction uses the ind mem insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L63-L68
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L63-L68

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.ind_mem_insert {x : V} {s : Finset V} (hx : x ∉ s) (p : V) :
    ind (p ∈ insert x s) = ind (p = x) + ind (p ∈ s) := by sorry
