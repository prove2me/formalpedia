-- Prove2me | Theorems.hex_99.hex_0f.Thm_UnitaryProducts_norm_taylor_sub_le_of_lipschitz_deriv_half_Icc
-- name    : UnitaryProducts.norm_taylor_sub_le_of_lipschitz_deriv_half_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:17.909238+00:00
-- url     : https://prove2.me/theorems/990f2a3c-4945-5907-83b7-6314141ac6c0
-- title:
--   Unitary Products: norm taylor sub le of lipschitz deriv half Icc
-- statement:
--   The Taylor bound with half the Lipschitz constant of the derivative, on any interval
--   (`norm_taylor_sub_le_of_lipschitz_deriv_half` on `[a, b]`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/UnitStepPathDAT.lean#L104-L113
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/UnitStepPathDAT.lean#L104-L113

module
public import Mathlib
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_taylor_sub_le_of_lipschitz_deriv_half_Icc (G Gd : ℝ → 𝕄) {a b ℓ : ℝ}
    (hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt G (Gd s) (Icc a b) s)
    (hGdlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖Gd t - Gd s‖ ≤ ℓ * |t - s|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖G t - G s - (t - s) • Gd s‖ ≤ ℓ / 2 * (t - s) ^ 2 := by sorry
