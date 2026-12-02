-- Prove2me | Theorems.hex_5a.hex_d9.Thm_UnitaryProducts_PaperProof_cut_log_band
-- name    : UnitaryProducts.PaperProof.cut_log_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:12.088751+00:00
-- url     : https://prove2.me/theorems/5ad9bb8c-de23-5bc0-8034-ed7900739611
-- title:
--   Paper Proof: cut log band
-- statement:
--   In a single open turn, membership in the real interval is exactly membership in
--   the walk's arc, and the circular gap is a lower bound for the real separation: the first
--   term of the display in the proof of Theorem 4.7 (`band_pair_gap_display`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L86-L122
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L86-L122

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]

theorem UnitaryProducts.PaperProof.cut_log_band {A U : 𝕄} (hA : A.IsHermitian) {α β : ℝ}
    (he : evol A 1 = U)
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π))
    (hβ2 : β < α + 2 * π)
    (hβ : Complex.exp (-I * (β : ℂ)) ∉ spectrum ℂ U) :
    α ∉ spectrum ℝ A ∧ β ∉ spectrum ℝ A ∧
      (∀ i j, hA.eigenvalues i ∈ Ioo α β → hA.eigenvalues j ∉ Ioo α β →
        circularGap U α β ≤ |hA.eigenvalues i - hA.eigenvalues j|) ∧
      (∀ i, hA.eigenvalues i ∈ Ioo α β ↔
        ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) =
          Complex.exp (-I * (hA.eigenvalues i : ℂ))) := by sorry
