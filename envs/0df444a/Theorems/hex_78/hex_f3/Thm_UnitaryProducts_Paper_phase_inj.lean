-- Prove2me | Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
-- name    : UnitaryProducts.Paper.phase_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:26:56.325358+00:00
-- url     : https://prove2.me/theorems/78f32c60-f6fc-5fc9-8127-3cf7ea8655ef
-- title:
--   Paper: phase inj
-- statement:
--   Phases in one open turn $(\alpha, \alpha + 2\pi)$ with the same $e^{-i\theta}$ are equal.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L48-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L48-L57

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.phase_inj {α x y : ℝ}
    (hx : x ∈ Ioo α (α + 2 * π)) (hy : y ∈ Ioo α (α + 2 * π))
    (he : Complex.exp (-I * (x : ℂ)) = Complex.exp (-I * (y : ℂ))) : x=y := by sorry
