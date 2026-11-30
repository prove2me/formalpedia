-- Prove2me | Theorems.hex_ce.hex_7b.Thm_Montgomery_mem_restrF
-- name    : Montgomery.mem_restrF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:06.788143+00:00
-- url     : https://prove2.me/theorems/ce7b88cd-8a24-4625-9588-5bdf4bbddf08
-- title:
--   Montgomery: mem restr F
-- statement:
--   The Montgomery construction uses the mem restr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L63-L63
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L63-L63

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}

theorem Montgomery.mem_restrF {T : Finset V} {a : {x // x ∈ U}} : a ∈ restrF U T ↔ a.1 ∈ T := by sorry
