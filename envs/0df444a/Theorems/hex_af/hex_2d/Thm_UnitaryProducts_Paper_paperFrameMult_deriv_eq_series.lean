-- Prove2me | Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
-- name    : UnitaryProducts.Paper.paperFrameMult_deriv_eq_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:17:49.488152+00:00
-- url     : https://prove2.me/theorems/af2ddd2a-03a9-5a09-8bff-4fd5888b92b0
-- title:
--   Paper: paper Frame Mult deriv eq series
-- statement:
--   The derivative of the closed scalar multiplier agrees with the derivative series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean#L54-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean#L54-L57

module
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.paperFrameMult_deriv_eq_series {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w < 2 * Real.pi) :
    deriv Corrector.frameMult w = Corrector.frameLip w := by sorry
