-- Prove2me | Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
-- name    : UnitaryProducts.Corrector.frameBound_abs_eq_frameMult
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:04.462861+00:00
-- url     : https://prove2.me/theorems/571cbbec-efd3-53ef-adb9-83cd533b8f7a
-- title:
--   Corrector: frame Bound abs eq frame Mult
-- statement:
--   **The majorant is the multiplier's closed form**: `𝔫(|x|) = θ(x)` for `|x| < 2π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L64-L75
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L64-L75

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameBound_abs_eq_frameMult {x : ℝ} (hx : |x| < 2 * π) :
    frameBound |x| = frameMult x := by sorry
