-- Prove2me | Theorems.hex_6f.hex_e7.Thm_Scott1980_Neighborhood_papplyEval_rel_Ypd_iff
-- name    : Scott1980.Neighborhood.papplyEval_rel_Ypd_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:30.547131+00:00
-- url     : https://prove2.me/theorems/6fe72777-5c91-5f66-bb78-9f3104e0587a
-- title:
--   Neighborhood: papply Eval rel Ypd iff
-- statement:
--   **Exercise 7.21 — `papply`'s relation at the level of `ℙ𝒟`-codes.** Over the canonical
--   presentations of Proposition 7.10 (function-space presentation `Pf`, domain `P`, codomain `Q`):
--   `papplyEval.rel (Y_Φc) (Y_Ac) (Y_Bc) ↔ ∀ g ∈ dl Φc, ∀ x ∈ dl Ac, ∃ y ∈ dl Bc, eval (Pf.X g)(P.X x)(Q.X y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L232-L254
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L232-L254

import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_fa.hex_c2.Def_Scott1980_Neighborhood_Exercise721
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}

theorem Scott1980.Neighborhood.papplyEval_rel_Ypd_iff {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    (Pf : ComputablePresentation (funSpace V W)) (P : ComputablePresentation V)
    (Q : ComputablePresentation W) {Φc Ac Bc : ℕ} :
    (papplyEval V W).rel ((funSpace V W).Ypd Pf Φc) (V.Ypd P Ac) (W.Ypd Q Bc)
      ↔ ∀ g ∈ decodeList Φc, ∀ x ∈ decodeList Ac, ∃ y ∈ decodeList Bc,
          (eval V W).rel (Pf.X g) (P.X x) (Q.X y) := by sorry
