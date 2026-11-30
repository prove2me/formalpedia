-- Prove2me | Theorems.hex_6e.hex_f9.Thm_Scott1980_Neighborhood_D_X_inter_spec
-- name    : Scott1980.Neighborhood.D_X_inter_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:17.554131+00:00
-- url     : https://prove2.me/theorems/6ef905bb-1a4f-5e22-881e-a7c1ea6d2dee
-- title:
--   Neighborhood: D X inter spec
-- statement:
--   **Theorem 8.8(c), Part 5 of 6, headline.** Given `D`-consistency of `c₁`, `c₂`,
--   `D_X (D_inter c₁ c₂) = D_X c₁ ∩ D_X c₂`. The hypothesis is already stated at the `V`-side (`D_X`'s
--   codomain *is* `P.X` of a raw index), so `myFoldl_inter_of_le` applies directly with `n :=
--   myFoldCode c₁`, `r := P.masterIdx`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L193-L212
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L193-L212

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)
variable {P qChar cons}

theorem Scott1980.Neighborhood.D_X_inter_spec
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) {c₁ c₂ : ℕ}
    (h : ∃ k, D_X P qChar cons k ⊆ D_X P qChar cons c₁ ∩ D_X P qChar cons c₂) :
    D_X P qChar cons (D_inter c₁ c₂) = D_X P qChar cons c₁ ∩ D_X P qChar cons c₂ := by sorry
