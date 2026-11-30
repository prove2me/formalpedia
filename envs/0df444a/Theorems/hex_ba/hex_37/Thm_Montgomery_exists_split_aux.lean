-- Prove2me | Theorems.hex_ba.hex_37.Thm_Montgomery_exists_split_aux
-- name    : Montgomery.exists_split_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:48:05.147187+00:00
-- url     : https://prove2.me/theorems/ba37cebf-6518-5ecd-a9a5-a9005ff37634
-- title:
--   Montgomery: exists split aux
-- statement:
--   The Montgomery construction uses the exists split aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L377-L443
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L377-L443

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

theorem Montgomery.exists_split_aux (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) :
    ∀ m : ℕ, ∀ (z : V → ℝ) (s : ℝ), #{u ∈ G.neighborFinset v | z u ≠ 0} ≤ m →
      (∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) →
      ∃ (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)),
        SplitOK G part v j 𝒜 ℬ ∧ SignOK j z 𝒜 ℬ ∧
          ∀ u, G.Adj v u → z u = splitValue j 𝒜 ℬ u := by sorry
