-- Prove2me | Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series
-- name    : UnitaryProducts.Paper.paperFrameOp_eq_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:19:02.069284+00:00
-- url     : https://prove2.me/theorems/5e618cfc-bee9-53fa-bdd3-1b14cfebd8c4
-- title:
--   Paper: paper Frame Op eq series
-- statement:
--   The matrix object in Definition 4.1 agrees with the operator series below width `2π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean#L60-L69
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean#L60-L69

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

theorem UnitaryProducts.Paper.paperFrameOp_eq_series {Ω : 𝕄} (hΩ : Ω.IsHermitian) {w : ℝ}
    (hw : w < 2 * Real.pi)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (E : 𝕄) :
    paperFrameOp Ω E = frameOp Ω E := by sorry
