-- Prove2me | Theorems.hex_67.hex_c8.Thm_Montgomery_aux_claim55
-- name    : Montgomery.aux_claim55
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:57:44.446968+00:00
-- url     : https://prove2.me/theorems/67c89da5-cc41-4db6-90cc-1cc2d713a27a
-- title:
--   Montgomery: aux claim55
-- statement:
--   The Montgomery construction uses the aux claim55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L128-L131
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L128-L131

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.aux_claim55 (n r W : ℝ) (hW : W ≠ 0) (hr : r ≠ 0) :
    2 * (n - W / r) * (6 * n * r ^ 2 / W ^ 2) = 12 * n ^ 2 * r ^ 2 / W ^ 2 - 12 * n * r / W := by sorry
