-- Prove2me | Theorems.hex_a7.hex_3c.Thm_SYK_MatrixAnalysis_sum_eigenvalues_eq_of_basis
-- name    : SYK.MatrixAnalysis.sum_eigenvalues_eq_of_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:41.514714+00:00
-- url     : https://prove2.me/theorems/a73c3357-955a-50ae-a2ca-212059c117ae
-- title:
--   Matrix Analysis: sum eigenvalues eq of basis
-- statement:
--   Sums of a function of the eigenvalues may be computed in any orthonormal eigenbasis.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L813-L831
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L813-L831

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem SYK.MatrixAnalysis.sum_eigenvalues_eq_of_basis (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) (ν : ι → ℝ) (he : ∀ j, T (e j) = (ν j : 𝕜) • e j)
    (f : ℝ → ℝ) :
    ∑ i, f (hT.eigenvalues rfl i) = ∑ j, f (ν j) := by sorry
