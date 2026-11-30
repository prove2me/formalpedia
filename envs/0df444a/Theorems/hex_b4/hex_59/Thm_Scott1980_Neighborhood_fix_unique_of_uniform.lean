-- Prove2me | Theorems.hex_b4.hex_59.Thm_Scott1980_Neighborhood_fix_unique_of_uniform
-- name    : Scott1980.Neighborhood.fix_unique_of_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:08:29.567209+00:00
-- url     : https://prove2.me/theorems/b4596710-e060-5d91-b378-5121c6ed385c
-- title:
--   Neighborhood: fix unique of uniform
-- statement:
--   **Exercise 4.11 (Scott 1981, PRG-19) — Plotkin's uniqueness.** Any assignment `F` of a
--   fixed-point operator to every domain satisfying (ii) `F_𝒟(f) = f(F_𝒟(f))` and (iii) the uniformity
--   law coincides with `fix`: `F_𝒟(f) = fix(f)` for every domain `𝒟` and every `f : 𝒟 → 𝒟`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L141-L164
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L141-L164

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap
universe u

theorem Scott1980.Neighborhood.fix_unique_of_uniform
    (F : ∀ {β : Type u} (W : NeighborhoodSystem β), ApproximableMap W W → W.Element)
    (hfixed : ∀ {β : Type u} (W : NeighborhoodSystem β) (g : ApproximableMap W W),
      g.toElementMap (F W g) = F W g)
    (huniform : ∀ {β γ : Type u} (W₀ : NeighborhoodSystem β) (W₁ : NeighborhoodSystem γ)
      (g₀ : ApproximableMap W₀ W₀) (g₁ : ApproximableMap W₁ W₁) (h : ApproximableMap W₀ W₁),
      h.toElementMap W₀.bot = W₁.bot →
      (∀ x, h.toElementMap (g₀.toElementMap x) = g₁.toElementMap (h.toElementMap x)) →
      h.toElementMap (F W₀ g₀) = F W₁ g₁)
    {α : Type u} (V : NeighborhoodSystem α) (f : ApproximableMap V V) :
    F V f = f.fixElement := by sorry
