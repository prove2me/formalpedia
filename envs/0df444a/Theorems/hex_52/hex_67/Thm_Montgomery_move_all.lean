-- Prove2me | Theorems.hex_52.hex_67.Thm_Montgomery_move_all
-- name    : Montgomery.move_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:06.559423+00:00
-- url     : https://prove2.me/theorems/5267e057-b632-4769-84b3-e41fff9bbf89
-- title:
--   Montgomery: move all
-- statement:
--   **Lemma 5.3.**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L135-L816
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L135-L816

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
set_option maxHeartbeats 4000000

theorem Montgomery.move_all {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {zv : V → ℝ} {z : V → V → ℝ} (hz : Corrections G part zv z)
    {W : Finset V} (hW : ∀ j, NeighbourRich G part j {x ∈ W | part x = j})
    (hWcard : ∀ j, r * #{x ∈ W | part x = j} = #W) (hWne : W.Nonempty) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      -- E1
      (∀ p q, G.Adj p q → ¬ (p ∈ W ∧ q ∈ W) → load r G ψ p q = z p q) ∧
      -- E2
      (∀ p q, G.Adj p q → p ∈ W → q ∈ W →
        |load r G ψ p q| ≤ 12 * n ^ 2 * r ^ 2 / #W ^ 2) ∧
      -- E3
      (∀ K ∈ G.cliqueFinset r, n * r ≤ 2 * #W → |ψ K| ≤ 135 * n ^ 2 * r ^ 2 / k G part univ) ∧
      ∀ K ∈ G.cliqueFinset r, #W ≤ n → |ψ K| ≤ moveAllBound G part n W K := by sorry
