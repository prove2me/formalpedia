-- Prove2me | Theorems.hex_56.hex_18.Thm_Montgomery_gadget_one
-- name    : Montgomery.gadget_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:42:32.815283+00:00
-- url     : https://prove2.me/theorems/56183ac7-3925-4daf-abe4-cba93d8cf197
-- title:
--   Montgomery: gadget one
-- statement:
--   **Lemma 4.2 (first gadget).**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L397-L909
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L397-L909

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 1000000

theorem Montgomery.gadget_one {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {j : Fin r} {v v' : V} (hv : part v = j) (hv' : part v' = j)
    (hne : v ≠ v') (u : Fin r → V)
    (hu : ∀ i, i ≠ j → part (u i) = i ∧ G.Adj v (u i) ∧ G.Adj v' (u i)) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      (∀ p q, p ≠ q → load r G ψ p q = target₁ ((univ.erase j).image u) v v' p q) ∧
      ∀ K ∈ G.cliqueFinset r,
        |ψ K| ≤ if #(K ∩ (univ.erase j).image u) = 1 ∧ #(K ∩ {v, v'}) = 1 then
            (2 : ℝ) * n ^ 2 / k G part univ
          else if #(K ∩ (univ.erase j).image u) = 0 ∧ #(K ∩ {v, v'}) = 1 then
            2 * r * n / k G part univ
          else 0 := by sorry
