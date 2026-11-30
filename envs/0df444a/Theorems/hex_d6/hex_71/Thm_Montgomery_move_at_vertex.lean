-- Prove2me | Theorems.hex_d6.hex_71.Thm_Montgomery_move_at_vertex
-- name    : Montgomery.move_at_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:47.836011+00:00
-- url     : https://prove2.me/theorems/d67130c2-f13d-512e-ac64-4c0e67e75ca7
-- title:
--   Montgomery: move at vertex
-- statement:
--   **Lemma 5.2.**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L115-L701
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L115-L701

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 1000000

theorem Montgomery.move_at_vertex {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {j : Fin r} {v : V} (hv : part v = j) (s : ℝ) (z : V → ℝ)
    (hz : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) {W : Finset V}
    (hW : NeighbourRich G part j W) (hWne : W.Nonempty) (hvW : v ∉ W) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      -- A1
      (∀ u, G.Adj v u → load r G ψ v u = z u) ∧
      -- A2
      (∀ p q, G.Adj p q → (p ∉ W ∧ p ≠ v ∧ q ∉ W ∧ q ≠ v) ∨ (¬ G.Adj v p ∧ ¬ G.Adj v q) →
        load r G ψ p q = 0) ∧
      -- A3
      (∀ u w, G.Adj u w → u ∈ W → G.Adj v w → |load r G ψ u w| ≤ 2 * |z w| / #W) ∧
      -- A4
      ∀ K ∈ G.cliqueFinset r, |ψ K| ≤ moveBound G part n v z W K := by sorry
