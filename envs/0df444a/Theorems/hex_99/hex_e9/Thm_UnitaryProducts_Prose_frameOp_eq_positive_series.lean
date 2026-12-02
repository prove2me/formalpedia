-- Prove2me | Theorems.hex_99.hex_e9.Thm_UnitaryProducts_Prose_frameOp_eq_positive_series
-- name    : UnitaryProducts.Prose.frameOp_eq_positive_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:48.681172+00:00
-- url     : https://prove2.me/theorems/99e9a714-dec1-5d55-bd2e-25bae7d32cf7
-- title:
--   Prose: frame Op eq positive series
-- statement:
--   Appendix A, the operator identity `N(ad Ω)(D) = ∑ νₙ ad_Ωⁿ(D)`,
--   with coefficients obtained from the cotangent partial fractions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L392-L398
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L392-L398

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.frameOp_eq_positive_series {d : ℕ} [NeZero d]
    (H D : Matrix (Fin d) (Fin d) ℂ) (hw : ‖adL H‖ < 2 * π) :
    frameOp H D = ∑' n : ℕ, (frameCoeff n : ℂ) • (adL H ^ n) D := by sorry
