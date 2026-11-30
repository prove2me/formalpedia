-- Prove2me | Theorems.hex_9d.hex_40.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_paired_eq
-- name    : Scott1980.Neighborhood.ApproximableMap.fixElement_paired_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:49:56.450618+00:00
-- url     : https://prove2.me/theorems/9d40433d-d648-527c-8a19-08bbaadd7e5f
-- title:
--   Approximable Map: fix Element paired eq
-- statement:
--   **Proposition 5.3 (Scott 1981, PRG-19).** Bekić's theorem: the least fixed point of
--   `F = ⟨τ, σ⟩` is the pair `⟨!x.τ(x, !y.σ(x,y)-coordinate), !y.σ(!x.τ(x,y), y)⟩`. Here the second
--   coordinate is `ystar = (outerOp τ σ).fixElement` and the first is `xstar = secFixX τ (ystar)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L79-L140
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L79-L140

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixElement_paired_eq (τ : ApproximableMap (prod V₀ V₁) V₀)
    (σ : ApproximableMap (prod V₀ V₁) V₁) :
    (paired τ σ).fixElement =
      pair ((secFixX τ).toElementMap (outerOp τ σ).fixElement) (outerOp τ σ).fixElement := by sorry
