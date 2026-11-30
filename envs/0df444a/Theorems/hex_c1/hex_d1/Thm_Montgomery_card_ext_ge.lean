-- Prove2me | Theorems.hex_c1.hex_d1.Thm_Montgomery_card_ext_ge
-- name    : Montgomery.card_ext_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:12:43.83193+00:00
-- url     : https://prove2.me/theorems/c1d15fe8-d955-47a1-ade1-a58c5ec651e1
-- title:
--   Montgomery: card ext ge
-- statement:
--   The common neighbourhood in part `i` of a set `t` of vertices outside part `i`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L217-L237
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L217-L237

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

theorem Montgomery.card_ext_ge {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (t : Finset V) (i : Fin r)
    (ht : ∀ y ∈ t, part y ≠ i) :
    (1 - #t * δ) * n ≤ #(ext G part t i) := by sorry
