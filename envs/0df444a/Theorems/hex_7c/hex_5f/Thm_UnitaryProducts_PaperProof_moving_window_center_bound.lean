-- Prove2me | Theorems.hex_7c.hex_5f.Thm_UnitaryProducts_PaperProof_moving_window_center_bound
-- name    : UnitaryProducts.PaperProof.moving_window_center_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:08:31.187302+00:00
-- url     : https://prove2.me/theorems/7c5f75b1-ce5d-52cf-8dca-c75cf953f2b8
-- title:
--   Paper Proof: moving window center bound
-- statement:
--   The local phase bound in Lemma A.2: shift the moving spectral window
--   by the fixed midpoint at the base point.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpectralProofSteps.lean#L27-L35
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpectralProofSteps.lean#L27-L35

module
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.moving_window_center_bound {θ a a₀ w : ℝ}
    (hθ : θ ∈ Icc a (a + w)) :
    |θ - (a₀ + w / 2)| ≤ |a - a₀| + w / 2 := by sorry
