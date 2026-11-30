-- Prove2me | Theorems.hex_5c.hex_8d.Thm_Scott1980_Neighborhood_apply_isComputableElement
-- name    : Scott1980.Neighborhood.apply_isComputableElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:38.317082+00:00
-- url     : https://prove2.me/theorems/5c8d6ce7-d13b-5a3b-a4c1-2cca46aa5fc3
-- title:
--   Neighborhood: apply is Computable Element
-- statement:
--   **Proposition 7.3 (consequence) (Scott 1981, PRG-19).** "If `f : 𝒟 → ℰ` is computable and
--   `x ∈ |𝒟|` is computable, then `f(x) ∈ |ℰ|` is also computable." Here `f(x) = {Yₘ ∣ ∃ Xₙ ∈ x, Xₙ f Yₘ}`
--   (`toElementMap`); surjectivity of `P` lets the witness `X` range over indices `n`, and the resulting
--   `∃ n, Xₙ ∈ x ∧ Xₙ f Yₘ` is r.e. by `REPred.and`/`REPred.proj`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L114-L126
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L114-L126

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.apply_isComputableElement {P : ComputablePresentation V} {Q : ComputablePresentation W}
    {f : ApproximableMap V W} (hf : IsComputableMap P Q f) {x : V.Element}
    (hx : IsComputableElement P x) : IsComputableElement Q (f.toElementMap x) := by sorry
