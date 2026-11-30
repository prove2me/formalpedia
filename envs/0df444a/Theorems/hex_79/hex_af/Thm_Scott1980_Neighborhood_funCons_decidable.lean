-- Prove2me | Theorems.hex_79.hex_af.Thm_Scott1980_Neighborhood_funCons_decidable
-- name    : Scott1980.Neighborhood.funCons_decidable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:36.915017+00:00
-- url     : https://prove2.me/theorems/79af6b80-2127-547b-a69f-b79b9019c78e
-- title:
--   Neighborhood: fun Cons decidable
-- statement:
--   **The function-space consistency relation is recursively decidable.** Given the binary
--   consistency deciders `fc0`/`fc1` of the two presentations, `(stepFun (funListOf (decodeList c)))` is
--   non-empty is recursively decidable in `c`. Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L604-L629
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L604-L629

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.funCons_decidable (fc0 fc1 : ℕ → ℕ)
    (hfc0 : ∀ s, fc0 s = 1 ↔ ∃ k, P₀.X k ⊆ P₀.X s.unpair.1 ∩ P₀.X s.unpair.2)
    (hfc1 : ∀ s, fc1 s = 1 ↔ ∃ k, P₁.X k ⊆ P₁.X s.unpair.1 ∩ P₁.X s.unpair.2)
    (hfc0p : Nat.Primrec fc0) (hfc1p : Nat.Primrec fc1) :
    RecDecidable (fun c =>
      (stepFun (funListOf P₀ P₁ (decodeList c)) : Set (ApproximableMap V₀ V₁)).Nonempty) := by sorry
