-- Prove2me | Theorems.hex_65.hex_5e.Thm_Scott1980_Neighborhood_subApprox_rel_Xenum_iff
-- name    : Scott1980.Neighborhood.subApprox_rel_Xenum_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:50.730483+00:00
-- url     : https://prove2.me/theorems/655e7211-caf7-52b0-8475-b3216e0afe68
-- title:
--   Neighborhood: sub Approx rel Xenum iff
-- statement:
--   **`subApprox`'s relation, specialized to `Xenum`.** `(Xenum n) subApprox (Xenum m)` holds iff,
--   whenever `m` is consistent, `sub` of `Xenum n`'s least map relates every coded step of `Xenum m`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L71-L77
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L71-L77

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}
variable (P : ComputablePresentation E) (gN : ℕ → ℕ)
  (hgN : ∀ c, gN c = 1 ↔
    (stepFun (funListOf P P (decodeList c)) : Set (ApproximableMap E E)).Nonempty)

theorem Scott1980.Neighborhood.subApprox_rel_Xenum_iff (n m : ℕ) :
    (subApprox (E := E)).rel (Xenum P P gN n) (Xenum P P gN m) ↔
      gN m = 1 → ∀ e ∈ decodeList m,
        (sub (toApproxMap ((funSpace E E).principal (Xenum_mem P P gN hgN n)))).rel
          (P.X e.unpair.1) (P.X e.unpair.2) := by sorry
