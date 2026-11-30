-- Prove2me | Theorems.hex_6e.hex_0e.Thm_Montgomery_load_single_of_mem
-- name    : Montgomery.load_single_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:18:58.664783+00:00
-- url     : https://prove2.me/theorems/6e0e1076-0e3f-409b-959c-5c02203e5ec1
-- title:
--   Montgomery: load single of mem
-- statement:
--   The Montgomery construction uses the load single of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L70-L74
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L70-L74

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

theorem Montgomery.load_single_of_mem {T : Finset V} (hT : T ∈ G.cliqueFinset r) (p q : V) :
    load r G (Pi.single T 1) p q = ind (p ∈ T) * ind (q ∈ T) := by sorry
