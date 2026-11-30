-- Prove2me | Theorems.hex_9e.hex_d2.Thm_Scott1980_Neighborhood_exists_stepFun_forall_PFmap_rel
-- name    : Scott1980.Neighborhood.exists_stepFun_forall_PFmap_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:17.416112+00:00
-- url     : https://prove2.me/theorems/9ed2efc0-c61e-5949-a827-58c635696f0f
-- title:
--   Neighborhood: exists step Fun forall PFmap rel
-- statement:
--   **Choice-free witness gathering (list of step constraints).** From a finite list `L` of
--   `ℙD × ℙE`-neighbourhood pairs `(A, B)`, each satisfied by `ℙf` (`(ℙf).rel A B`), build a *single*
--   finite list `M` of `D × E`-pairs, `f`-related and covering every generator of every `A` in `L`, such
--   that *any* `g` agreeing with `f` on `M` again satisfies `(ℙg).rel A B` for every `(A, B) ∈ L`. This is
--   exactly "continuity of `f ↦ ℙf`, unwound to finite data": `M` is the finite portion of `f` that
--   already forces `ℙf`'s membership in every step-neighbourhood of `L`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L369-L407
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L369-L407

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.exists_stepFun_forall_PFmap_rel (f : ApproximableMap V W) :
    ∀ (L : List (Set (Set α) × Set (Set β))),
      (∀ p ∈ L, V.PDmem p.1 ∧ W.PDmem p.2) → (∀ p ∈ L, (PFmap f).rel p.1 p.2) →
      ∃ M : List (Set α × Set β), (∀ p ∈ M, V.mem p.1 ∧ W.mem p.2) ∧
        (∀ p ∈ M, f.rel p.1 p.2) ∧
        ∀ g : ApproximableMap V W, (∀ p ∈ M, g.rel p.1 p.2) → ∀ p ∈ L, (PFmap g).rel p.1 p.2 := by sorry
