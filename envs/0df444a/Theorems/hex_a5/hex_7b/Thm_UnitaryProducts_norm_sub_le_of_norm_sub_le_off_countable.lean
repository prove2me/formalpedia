-- Prove2me | Theorems.hex_a5.hex_7b.Thm_UnitaryProducts_norm_sub_le_of_norm_sub_le_off_countable
-- name    : UnitaryProducts.norm_sub_le_of_norm_sub_le_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:35.727905+00:00
-- url     : https://prove2.me/theorems/a57b0679-2b18-5055-bb81-cca813f74cbf
-- title:
--   Unitary Products: norm sub le of norm sub le off countable
-- statement:
--   **Duhamel for two Hamiltonians, with a countable exceptional set** (the comparison lemma).
--   Continuous evolutions under Hermitian `K` and `K'` that stay within `η` of each other on
--   `[a, b] \ S` drift apart by at most `η (b - a)`, when `U` starts as a contraction (the evolution
--   then keeps `‖U‖ ≤ 1`).  The equations and the bound are required only outside the countable set
--   `S`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L352-L362
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L352-L362

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_sub_le_of_norm_sub_le_off_countable {K K' U U' : ℝ → 𝕄} {a b η : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b) (hK : ∀ t ∈ Icc a b, t ∉ S → (K t).IsHermitian)
    (hK' : ∀ t ∈ Icc a b, t ∉ S → (K' t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hU'c : ContinuousOn U' (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (K t * U t)) (Icc a b) t)
    (hU' : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U' (-I • (K' t * U' t)) (Icc a b) t) (hUa : ‖U
      a‖ ≤ 1)
    (hη : ∀ t ∈ Icc a b, t ∉ S → ‖K t - K' t‖ ≤ η) :
    ‖U b - U' b‖ ≤ ‖U a - U' a‖ + η * (b - a) := by sorry
