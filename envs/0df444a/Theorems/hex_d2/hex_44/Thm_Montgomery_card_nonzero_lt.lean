-- Prove2me | Theorems.hex_d2.hex_44.Thm_Montgomery_card_nonzero_lt
-- name    : Montgomery.card_nonzero_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:46.013566+00:00
-- url     : https://prove2.me/theorems/d244249f-d4e4-49c3-a6c9-886dd0e0acb9
-- title:
--   Montgomery: card nonzero lt
-- statement:
--   The Montgomery construction uses the card nonzero lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L216-L230
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L216-L230

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.card_nonzero_lt {v : V} {z z' : V → ℝ} (hR : ∀ u, z' u = 0 ∨ 0 < z' u * z u) {us : V}
    (hus : G.Adj v us) (hz : z us ≠ 0) (hz' : z' us = 0) :
    #{u ∈ G.neighborFinset v | z' u ≠ 0} < #{u ∈ G.neighborFinset v | z u ≠ 0} := by sorry
