-- Prove2me | Theorems.hex_d7.hex_87.Thm_Scott1980_Neighborhood_exists_principal_iterMap
-- name    : Scott1980.Neighborhood.exists_principal_iterMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:44:14.997129+00:00
-- url     : https://prove2.me/theorems/d7876bd0-9f07-544e-865b-19dd6150cb42
-- title:
--   Neighborhood: exists principal iter Map
-- statement:
--   **Theorem 4.2 (Scott 1981, PRG-19) — Scott's equation (∗), hard half.** A finite `f`-chain
--   `Δ (toApproxMap φ)ⁿ X` factors through a *single* finite approximant `F ∈ φ`: there is a
--   neighbourhood `W ∈ φ` whose least map already realizes the same chain `Δ (↑W)ⁿ X`. The witness `W`
--   is accumulated as the intersection of the (finitely many) step-neighbourhoods used by the chain,
--   which lies in `φ` because `φ` is a filter.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L253-L280
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L253-L280

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap

theorem Scott1980.Neighborhood.exists_principal_iterMap (V : NeighborhoodSystem α) (φ : (funSpace V V).Element) :
    ∀ (n : ℕ) (X : Set α), ((toApproxMap φ).iterMap n).rel V.master X →
      ∃ (W : Set (ApproximableMap V V)) (hw : φ.mem W),
        ((toApproxMap ((funSpace V V).principal (φ.sub hw))).iterMap n).rel V.master X := by sorry
