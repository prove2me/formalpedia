-- Prove2me | Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
-- name    : UnitaryProducts.Paper.paperFrameMult_eq_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:17:32.073577+00:00
-- url     : https://prove2.me/theorems/b023fa00-7dfb-5163-afdf-a57d22322775
-- title:
--   Paper: paper Frame Mult eq series
-- statement:
--   The closed scalar multiplier agrees with its absolutely convergent series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean#L49-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean#L49-L51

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

theorem UnitaryProducts.Paper.paperFrameMult_eq_series {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * Real.pi) :
    Corrector.frameMult w = Corrector.frameBound w := by sorry
