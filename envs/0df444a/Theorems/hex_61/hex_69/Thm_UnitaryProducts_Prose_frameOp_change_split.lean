-- Prove2me | Theorems.hex_61.hex_69.Thm_UnitaryProducts_Prose_frameOp_change_split
-- name    : UnitaryProducts.Prose.frameOp_change_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:17.050619+00:00
-- url     : https://prove2.me/theorems/61692678-cf76-5363-b38d-4c9f1f7df4fc
-- title:
--   Prose: frame Op change split
-- statement:
--   Section 4.1, proof of the periodic-corrector bounds: split the change in the frame
--   multiplier into its argument change and its operator change, before bounding each norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L40-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L40-L50

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.frameOp_change_split (Ω Ω' D D' : 𝕄) :
    ‖frameOp Ω' D' - frameOp Ω D‖ ≤
      ‖frameOp Ω' (D' - D)‖ +
      ‖(positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)) D‖ := by sorry
