-- Prove2me | Theorems.hex_74.hex_5e.Thm_Scott1980_Neighborhood_funCons_iff
-- name    : Scott1980.Neighborhood.funCons_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:41.325871+00:00
-- url     : https://prove2.me/theorems/745eb2f7-d579-5f43-8cbe-379db60db172
-- title:
--   Neighborhood: fun Cons iff
-- statement:
--   **Proposition 3.9(i) as a bounded bitmask quantifier.** The function-space neighbourhood coded by
--   `decodeList c` is non-empty iff for every bitmask `b < 2^c`, consistency of the selected inputs in
--   `𝒟₀` forces consistency of the selected outputs in `𝒟₁`. Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L582-L599
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L582-L599

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.funCons_iff (c : ℕ) :
    (stepFun (funListOf P₀ P₁ (decodeList c)) : Set (ApproximableMap V₀ V₁)).Nonempty ↔
      ∀ b, b < 2 ^ c →
        V₀.mem (interFrom P₀ V₀.master ((bitSelect (decodeList c) b).map (fun e => e.unpair.1))) →
          V₁.mem (interFrom P₁ V₁.master ((bitSelect (decodeList c) b).map (fun e => e.unpair.2))) := by sorry
