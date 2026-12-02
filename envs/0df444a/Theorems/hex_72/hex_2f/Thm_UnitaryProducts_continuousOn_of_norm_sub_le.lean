-- Prove2me | Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
-- name    : UnitaryProducts.continuousOn_of_norm_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:17:54.806061+00:00
-- url     : https://prove2.me/theorems/722fe976-4e2f-5487-a992-1865c79b19b1
-- title:
--   Unitary Products: continuous On of norm sub le
-- statement:
--   A real-parameter norm Lipschitz bound implies continuity on its domain.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerSeries.lean#L70-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerSeries.lean#L70-L76

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.continuousOn_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {H : ℝ → E} {S : Set ℝ} {L : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ S, ‖H t - H s‖ ≤ L * |t - s|) :
    ContinuousOn H S := by sorry
