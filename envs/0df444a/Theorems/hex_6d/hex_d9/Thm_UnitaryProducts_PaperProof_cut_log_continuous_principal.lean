-- Prove2me | Theorems.hex_6d.hex_d9.Thm_UnitaryProducts_PaperProof_cut_log_continuous_principal
-- name    : UnitaryProducts.PaperProof.cut_log_continuous_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:12.039072+00:00
-- url     : https://prove2.me/theorems/6dd9c9da-465b-5ccb-9ffc-10ab1b6568c9
-- title:
--   Paper Proof: cut log continuous principal
-- statement:
--   Theorem 4.7: continuity follows directly from the moving-cut principal-log
--   formula and Mathlib's continuity of continuous functional calculus on the slit plane.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L56-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L56-L80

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

theorem UnitaryProducts.PaperProof.cut_log_continuous_principal (W G : ℝ → 𝕄) (α : ℝ → ℝ)
    (hW : ContinuousOn W K) (ha : ContinuousOn α K)
    (hG : ∀ s ∈ K, (G s).IsHermitian)
    (he : ∀ s ∈ K, evol (G s) 1 = W s)
    (hopen : ∀ s ∈ K, ∀ x ∈ spectrum ℝ (G s), x ∈ Ioo (α s) (α s + 2 * π)) :
    ContinuousOn G K := by sorry
