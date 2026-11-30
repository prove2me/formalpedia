-- Prove2me | Theorems.hex_6b.hex_65.Thm_Montgomery_exists_split
-- name    : Montgomery.exists_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:48:24.950656+00:00
-- url     : https://prove2.me/theorems/6b653b24-0e5d-4f17-b9ef-d0ce7baed50f
-- title:
--   Montgomery: exists split
-- statement:
--   **Lemma 4.4**, with the absolute identity (5.1).
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L446-L452
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L446-L452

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

theorem Montgomery.exists_split (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) (s : ℝ)
    (z : V → ℝ) (hz : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) :
    ∃ (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)),
      SplitOK G part v j 𝒜 ℬ ∧ SignOK j z 𝒜 ℬ ∧
      ∀ u, G.Adj v u → z u = splitValue j 𝒜 ℬ u ∧ |z u| = splitAbs j 𝒜 ℬ u := by sorry
