-- Prove2me | Theorems.hex_5f.hex_1f.Thm_UnitaryProducts_PaperProof_norm_unifiedFrameError_le
-- name    : UnitaryProducts.PaperProof.norm_unifiedFrameError_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:55.902039+00:00
-- url     : https://prove2.me/theorems/5f1ffb3b-343e-54ef-8d72-1b00b6fe0961
-- title:
--   Paper Proof: norm unified Frame Error le
-- statement:
--   The estimate for `F(A)` in Lemma A.3 sums all `n` insertion bounds.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L137-L179
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L137-L179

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

theorem UnitaryProducts.PaperProof.norm_unifiedFrameError_le [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (A D : 𝕄) :
    ‖unifiedFrameError Ω A D‖ ≤ 2 * frameLip w * ‖A‖ * ‖D‖ := by sorry
