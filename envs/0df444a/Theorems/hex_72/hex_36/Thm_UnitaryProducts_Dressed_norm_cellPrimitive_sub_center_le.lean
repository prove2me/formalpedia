-- Prove2me | Theorems.hex_72.hex_36.Thm_UnitaryProducts_Dressed_norm_cellPrimitive_sub_center_le
-- name    : UnitaryProducts.Dressed.norm_cellPrimitive_sub_center_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:04.514856+00:00
-- url     : https://prove2.me/theorems/7236d2ec-869a-5f8d-b8c9-6dc8f55fa68d
-- title:
--   Dressed: norm cell Primitive sub center le
-- statement:
--   The integral term of the corrector moves by at most $(s-\frac12)^2\|D\|/2$ away from the
--   center, since its derivative has norm $|s-\frac12|\|D\|$ (proof of Lemma A.1).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointFrame.lean#L70-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointFrame.lean#L70-L74

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Dressed.norm_cellPrimitive_sub_center_le (h D : 𝕄) (hh : h.IsHermitian) (s : ℝ) :
    ‖cellPrimitive h D s-cellPrimitive h D (1/2)‖ ≤ (s-1/2)^2/2*‖D‖ := by sorry
