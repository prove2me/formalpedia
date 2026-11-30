-- Prove2me | Theorems.hex_5b.hex_27.Thm_Montgomery_card_cl_through_le
-- name    : Montgomery.card_cl_through_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:12:19.977875+00:00
-- url     : https://prove2.me/theorems/5b2767be-ad0b-49a4-b522-24ba46dc5841
-- title:
--   Montgomery: card cl through le
-- statement:
--   The cliques of `cl I` through a vertex `z` of part `i ∈ I` are at most `k_{I∖{i}}`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L141-L147
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L141-L147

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

theorem Montgomery.card_cl_through_le (hG : IsPartite G part) (I : Finset (Fin r)) (z : V)
    (hz : part z ∈ I) :
    #{t ∈ cl G part I | z ∈ t} ≤ k G part (I.erase (part z)) := by sorry
