-- Prove2me | Theorems.hex_92.hex_46.Thm_Montgomery_move_to_clique
-- name    : Montgomery.move_to_clique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:01:20.224808+00:00
-- url     : https://prove2.me/theorems/9246d00a-2605-4b1c-b9fd-b38dbab49927
-- title:
--   Montgomery: move to clique
-- statement:
--   **Lemma 5.6.**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L230-L755
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L230-L755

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
set_option maxHeartbeats 4000000

theorem Montgomery.move_to_clique {n : ℕ} (hD : Dense G part n (1 / (16 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 16 * r ^ 2 ≤ n) {zv : V → ℝ} {z : V → V → ℝ} (hz : Corrections G part zv z)
    (hzero : ∀ i, ∑ v ∈ P part i, zv v = 0) {K : Finset V} (hK : K ∈ G.cliqueFinset r) :
    ∃ φ : Finset V → ℝ,
      -- H1
      (∀ p q, G.Adj p q → load r G φ p q = z p q) ∧
      -- H2
      ∀ K' ∈ G.cliqueFinset r, |φ K'| ≤ cliqueBound G part n K K' := by sorry
