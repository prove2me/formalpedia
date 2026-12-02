-- Prove2me | Theorems.hex_b8.hex_b3.Thm_UnitaryProducts_norm_leak_sub_le_of_contraction
-- name    : UnitaryProducts.norm_leak_sub_le_of_contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:31.282341+00:00
-- url     : https://prove2.me/theorems/b8b36075-f5da-5b29-be14-64ddf1a7def7
-- title:
--   Unitary Products: norm leak sub le of contraction
-- statement:
--   **Leakage comparison with one contraction** (the unnumbered leakage comparison).  For projectors
--   `P₀`, `P₀'`,
--   `Pₜ'` and a contraction `U`, every matrix `U'` satisfies
--   $\|(1-P'_t)U'P'_0-(1-P_t)UP_0\|\le\|P_t-P'_t\|+\|U'-U\|+\|P'_0-P_0\|$. The proof is the paper's
--   three-term identity, each term bounded using that projectors and `U` are contractions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean#L43-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean#L43-L57

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_leak_sub_le_of_contraction {P₀ P₀' Pₜ Pₜ' U U' : 𝕄} (hP₀ : IsStarProjection P₀)
    (hP₀' : IsStarProjection P₀') (hPₜ' : IsStarProjection Pₜ') (hU : ‖U‖ ≤ 1) :
    ‖(1 - Pₜ') * U' * P₀' - (1 - Pₜ) * U * P₀‖
      ≤ ‖Pₜ - Pₜ'‖ + ‖U' - U‖ + ‖P₀' - P₀‖ := by sorry
