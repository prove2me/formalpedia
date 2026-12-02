-- Prove2me | Theorems.hex_84.hex_fa.Thm_UnitaryProducts_PaperProof_norm_frameOp_sub_zero_le
-- name    : UnitaryProducts.PaperProof.norm_frameOp_sub_zero_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:11.276311+00:00
-- url     : https://prove2.me/theorems/84fa01ac-c233-5515-b4a8-1c753788f9ce
-- title:
--   Paper Proof: norm frame Op sub zero le
-- statement:
--   The positive series bounds `N(ad Ω)-N(0)` by `N(w)-N(0)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L253-L269
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L253-L269

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.norm_frameOp_sub_zero_le [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖frameOp Ω D - (frameBound 0 : ℂ) • D‖ ≤
      (frameBound w - frameBound 0) * ‖D‖ := by sorry
