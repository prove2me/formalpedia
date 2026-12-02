-- Prove2me | Theorems.hex_92.hex_0f.Thm_UnitaryProducts_Regulated_translate_to_zero
-- name    : UnitaryProducts.Regulated.translate_to_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:55.446169+00:00
-- url     : https://prove2.me/theorems/920fdd11-b8d0-5a89-9fae-725713c10927
-- title:
--   Regulated: translate to zero
-- statement:
--   Translating $[a,b]$ to $[0, b - a]$ preserves regulatedness.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedDuhamel.lean#L43-L48
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedDuhamel.lean#L43-L48

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_42.hex_15.Def_UnitaryProducts_Evolution_RegulatedDuhamel
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Regulated

theorem UnitaryProducts.Regulated.translate_to_zero {H : ℝ → 𝕄} {a b : ℝ}
    (hH : Regulated H a b) : Regulated (fun t ↦ H (t + a)) 0 (b - a) := by sorry
