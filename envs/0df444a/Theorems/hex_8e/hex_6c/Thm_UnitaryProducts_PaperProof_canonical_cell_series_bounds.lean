-- Prove2me | Theorems.hex_8e.hex_6c.Thm_UnitaryProducts_PaperProof_canonical_cell_series_bounds
-- name    : UnitaryProducts.PaperProof.canonical_cell_series_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:41.798618+00:00
-- url     : https://prove2.me/theorems/8e6cf99f-52be-58eb-84cd-4a02ffd38a03
-- title:
--   Paper Proof: canonical cell series bounds
-- statement:
--   Lemma A.3 expressed through its convergent series for integration along a mesh.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L245-L276
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L245-L276

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.canonical_cell_series_bounds {Ω : ℝ → 𝕄} {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hΩ : IsTimeDepHamiltonian Ω)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 2 Ω (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (derivWithin Ω (Icc (0 : ℝ) 1) s))
      (Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (‖derivWithin (fun t ↦ frameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameBound w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * frameLip w * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) ∧
      (‖derivWithin (fun t ↦ frameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameBound w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * frameLip w * ‖derivWithin (fun t ↦ evol (Ω t) 1) (Icc (0 : ℝ) 1) s‖ *
            ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ +
          (frameBound w - frameBound 0) * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) := by sorry
