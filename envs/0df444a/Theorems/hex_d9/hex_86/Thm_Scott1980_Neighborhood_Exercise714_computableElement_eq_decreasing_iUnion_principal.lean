-- Prove2me | Theorems.hex_d9.hex_86.Thm_Scott1980_Neighborhood_Exercise714_computableElement_eq_decreasing_iUnion_principal
-- name    : Scott1980.Neighborhood.Exercise714.computableElement_eq_decreasing_iUnion_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:07.061143+00:00
-- url     : https://prove2.me/theorems/d986809e-9674-5c9b-8882-f091c0d22c3e
-- title:
--   Exercise714: computable Element eq decreasing i Union principal
-- statement:
--   **Exercise 7.14, Half 2 (Scott 1981, PRG-19).** Every computable element `y ∈ |ℰ|` can be
--   written `y = ⋃ {↑Y_{t(i)} ∣ i ∈ ℕ}` with `t : ℕ → ℕ` primitive recursive and the approximations
--   *decreasing*, `Y_{t(i+1)} ⊆ Y_{t(i)}`.
--
--   The index set `{m ∣ Yₘ ∈ y}` is r.e. (`IsComputableElement`) and non-empty (it contains the master
--   `Δ`, by `y.master_mem`), so Half 1's `repred_exists_primrec_range` lists it as the range of a
--   primitive recursive `r₀`. Running intersections (`tFun Q r₀`) turn this into a decreasing chain whose
--   members are still in `y` (a filter is closed under `∩`) and still cofinal in `y` (each
--   `Y_{t(i)} ⊆ Y_{r₀(i)}`), so the principal-filter union is unchanged.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L185-L233
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L185-L233

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise714
open NeighborhoodSystem Domain.Recursive Scott1980.Neighborhood
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise714.computableElement_eq_decreasing_iUnion_principal {W : NeighborhoodSystem β}
    (Q : ComputablePresentation W) {y : W.Element} (hy : IsComputableElement Q y) :
    ∃ t : ℕ → ℕ, Nat.Primrec t ∧
      (∀ i, Q.X (t (i + 1)) ⊆ Q.X (t i)) ∧
      (∀ Z, y.mem Z ↔ ∃ i, (W.principal (Q.mem_X (t i))).mem Z) := by sorry
