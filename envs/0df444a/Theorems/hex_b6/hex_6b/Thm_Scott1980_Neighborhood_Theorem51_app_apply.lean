-- Prove2me | Theorems.hex_b6.hex_6b.Thm_Scott1980_Neighborhood_Theorem51_app_apply
-- name    : Scott1980.Neighborhood.Theorem51.app_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:47:04.438157+00:00
-- url     : https://prove2.me/theorems/b66b0d23-dc2a-51cc-aa8c-7e1425cebfd9
-- title:
--   Theorem51: app apply
-- statement:
--   **Theorem 5.1, application case (Scott 1981, PRG-19).** If `⟦σ₀⟧ : Γ → (𝒟₀ → 𝒟₁)` and
--   `⟦σ₁⟧ : Γ → 𝒟₀` are approximable, then `σ₀(σ₁)` is interpreted by `eval ∘ ⟨⟦σ₀⟧, ⟦σ₁⟧⟩`
--   (approximable by Thm 3.11 and Thm 2.5), with value `(σ₀ w)(σ₁ w)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L78-L82
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L78-L82

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51

theorem Scott1980.Neighborhood.Theorem51.app_apply (F : ApproximableMap V₂ (funSpace V₀ V₁)) (G : ApproximableMap V₂ V₀)
    (w : V₂.Element) :
    ((evalMap V₀ V₁).comp (paired F G)).toElementMap w
      = (toApproxMap (F.toElementMap w)).toElementMap (G.toElementMap w) := by sorry
