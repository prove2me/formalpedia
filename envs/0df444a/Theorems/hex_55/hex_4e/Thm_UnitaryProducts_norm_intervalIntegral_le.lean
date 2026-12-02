-- Prove2me | Theorems.hex_55.hex_4e.Thm_UnitaryProducts_norm_intervalIntegral_le
-- name    : UnitaryProducts.norm_intervalIntegral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:07:46.143366+00:00
-- url     : https://prove2.me/theorems/554e0f79-d60f-5a0c-b819-1219b13c12bc
-- title:
--   Unitary Products: norm interval Integral le
-- statement:
--   A constant bound on the integrand bounds the integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DysonSeries.lean#L30-L34
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DysonSeries.lean#L30-L34

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_intervalIntegral_le {f : ℝ → 𝕄} {a t C : ℝ} (hat : a ≤ t)
    (h : ∀ s ∈ Icc a t, ‖f s‖ ≤ C) : ‖∫ s in a..t, f s‖ ≤ C * (t - a) := by sorry
