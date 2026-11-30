-- Prove2me | Theorems.hex_a0.hex_cb.Thm_Montgomery_abs_load_le_of_move
-- name    : Montgomery.abs_load_le_of_move
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:54:44.140192+00:00
-- url     : https://prove2.me/theorems/a0cb1a79-d420-49fd-9e29-d28b131f7bac
-- title:
--   Montgomery: abs load le of move
-- statement:
--   A weighting with the properties A2 and A3 of Lemma 5.2 at `w` changes an edge `pq` avoiding
--   `w` only through an endpoint in `W_w` and the other endpoint adjacent to `w`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L47-L72
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L47-L72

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

theorem Montgomery.abs_load_le_of_move (hG : IsPartite G part) {w : V} {zw : V → ℝ} {Ww : Finset V}
    (hWw : ∀ y ∈ Ww, part y = part w) {ψ : Finset V → ℝ}
    (h2 : ∀ p q, G.Adj p q → (p ∉ Ww ∧ p ≠ w ∧ q ∉ Ww ∧ q ≠ w) ∨
      (¬ G.Adj w p ∧ ¬ G.Adj w q) → load r G ψ p q = 0)
    (h3 : ∀ u x, G.Adj u x → u ∈ Ww → G.Adj w x → |load r G ψ u x| ≤ 2 * |zw x| / #Ww)
    {p q : V} (hpq : G.Adj p q) (hpw : p ≠ w) (hqw : q ≠ w) :
    |load r G ψ p q| ≤ ind (p ∈ Ww ∧ G.Adj w q) * (2 * |zw q| / #Ww) +
      ind (q ∈ Ww ∧ G.Adj w p) * (2 * |zw p| / #Ww) := by sorry
