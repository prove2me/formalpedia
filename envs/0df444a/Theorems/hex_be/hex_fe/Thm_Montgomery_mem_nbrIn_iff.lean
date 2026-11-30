-- Prove2me | Theorems.hex_be.hex_fe.Thm_Montgomery_mem_nbrIn_iff
-- name    : Montgomery.mem_nbrIn_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:31:46.144681+00:00
-- url     : https://prove2.me/theorems/befe6dea-9b03-441c-94e1-89d4326f5470
-- title:
--   Montgomery: mem nbr In iff
-- statement:
--   The Montgomery construction uses the mem nbr In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L49-L50
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L49-L50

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

theorem Montgomery.mem_nbrIn_iff {v u : V} {i : Fin r} : u ∈ nbrIn G part v i ↔ G.Adj v u ∧ part u = i := by sorry
