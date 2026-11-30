-- Prove2me | Theorems.hex_4d.hex_f1.Thm_Montgomery_total_single_of_mem
-- name    : Montgomery.total_single_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:19:07.882875+00:00
-- url     : https://prove2.me/theorems/4df1aea0-0ee9-49f2-8e38-d660bb572c5a
-- title:
--   Montgomery: total single of mem
-- statement:
--   The Montgomery construction uses the total single of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L76-L78
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L76-L78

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

theorem Montgomery.total_single_of_mem {T : Finset V} (hT : T ∈ G.cliqueFinset r) :
    total r G (Pi.single T 1) = 1 := by sorry
