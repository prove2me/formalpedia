-- Prove2me | Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
-- name    : Montgomery.mem_cl_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:31:08.902866+00:00
-- url     : https://prove2.me/theorems/4969b7ff-43a4-5c06-ae6e-ac790f378507
-- title:
--   Montgomery: mem cl iff
-- statement:
--   The Montgomery construction uses the mem cl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L67-L75
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L67-L75

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.mem_cl_iff (hG : IsPartite G part) {I : Finset (Fin r)} {t : Finset V} :
    t ∈ cl G part I ↔ G.IsClique (t : Set V) ∧ t.image part = I := by sorry
