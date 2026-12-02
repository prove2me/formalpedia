-- Prove2me | Theorems.hex_ab.hex_16.Thm_UnitaryProducts_Prose_frameOp_split_norm_bound
-- name    : UnitaryProducts.Prose.frameOp_split_norm_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:24.694997+00:00
-- url     : https://prove2.me/theorems/ab166216-d216-5233-9285-faf89c7fa0cc
-- title:
--   Prose: frame Op split norm bound
-- statement:
--   Section 4.1, the second inequality of the multiplier-splitting display: the sum of
--   the two individual multiplier norms satisfies the stated width bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L227-L262
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L227-L262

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

theorem UnitaryProducts.Prose.frameOp_split_norm_bound [NeZero d] {Ω Ω' D D' : 𝕄} {c c' w : ℝ}
    (hw : w < 2 * Real.pi) (hwidth : ‖Ω - (c : ℂ) • 1‖ ≤ w / 2)
    (hwidth' : ‖Ω' - (c' : ℂ) • 1‖ ≤ w / 2) :
    ‖frameOp Ω' (D' - D)‖ +
      ‖(positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)) D‖ ≤
      frameBound w * ‖D' - D‖ + 2 * frameLip w * ‖Ω' - Ω‖ * ‖D‖ := by sorry
