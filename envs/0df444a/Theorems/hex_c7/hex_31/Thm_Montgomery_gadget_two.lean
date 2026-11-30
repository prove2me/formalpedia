-- Prove2me | Theorems.hex_c7.hex_31.Thm_Montgomery_gadget_two
-- name    : Montgomery.gadget_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:42:31.497427+00:00
-- url     : https://prove2.me/theorems/c7312883-7ecc-4d7b-b254-ee8f4a687a28
-- title:
--   Montgomery: gadget two
-- statement:
--   **Lemma 4.3 (second gadget).**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L116-L385
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L116-L385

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

theorem Montgomery.gadget_two {n : ℕ} (hD : Dense G part n (1 / (16 * (r : ℝ)))) {i j : Fin r}
    {v v' u₁ u₂ : V} (hij : i ≠ j) (hv : part v = i) (hv' : part v' = i) (hu₁ : part u₁ = j)
    (hu₂ : part u₂ = j) (hvv' : v ≠ v') (huu : u₁ ≠ u₂) (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂)
    (h₃ : G.Adj v' u₁) (h₄ : G.Adj v' u₂) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      (∀ p q, load r G ψ p q = target₂ v v' u₁ u₂ p q) ∧
      ∀ K ∈ G.cliqueFinset r,
        |ψ K| ≤ if #(K ∩ {v, v', u₁, u₂}) = 2 then (2 : ℝ) * n ^ 2 / k G part univ else 0 := by sorry
