-- Prove2me | Theorems.hex_d5.hex_de.Thm_PvsNP_SliceTopCoefficient_top_coefficients_agree_across_slices
-- name    : PvsNP.SliceTopCoefficient.top_coefficients_agree_across_slices
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T18:56:54.250089+00:00
-- url     : https://prove2.me/theorems/d5de5713-fd18-50a9-857c-99c14e26ae81
-- title:
--   Top coefficients coincide in the two slices of a degree-bounded Boolean table
-- statement:
--   For a Boolean table in characteristic two whose subset-sum coefficients above a given degree vanish, the two slices along a coordinate have the same coefficient on every support at the degree limit that avoids the sliced coordinate.
-- source:
--   Midpoint state lower bound for expanding Reed–Muller information sets in ordinal order.

import Mathlib

theorem PvsNP.SliceTopCoefficient.top_coefficients_agree_across_slices {Index : Type*} [DecidableEq Index]
    (values : Finset Index → ZMod 2) (coordinate : Index) (term : Finset Index)
    (fresh : coordinate ∉ term) (degree : ℕ) (top : term.card = degree)
    (degreeBound : ∀ support : Finset Index, degree < support.card →
      (∑ point ∈ support.powerset, values point) = 0) :
    (∑ point ∈ term.powerset, values point) =
      ∑ point ∈ term.powerset, values (insert coordinate point) := by sorry
