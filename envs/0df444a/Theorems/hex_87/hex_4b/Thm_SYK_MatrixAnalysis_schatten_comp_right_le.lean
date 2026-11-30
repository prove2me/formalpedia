-- Prove2me | Theorems.hex_87.hex_4b.Thm_SYK_MatrixAnalysis_schatten_comp_right_le
-- name    : SYK.MatrixAnalysis.schatten_comp_right_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:39.759063+00:00
-- url     : https://prove2.me/theorems/874b8c30-934b-5523-8f3a-05d93cfce9ff
-- title:
--   Matrix Analysis: schatten comp right le
-- statement:
--   The Matrix Analysis construction uses the schatten comp right le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L757-L766
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L757-L766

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
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl

theorem SYK.MatrixAnalysis.schatten_comp_right_le (T S : E →ₗ[𝕜] E) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ v, ‖S v‖ ≤ C * ‖v‖) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ range (Module.finrank 𝕜 E), (T ∘ₗ S).singularValues i ^ p) ^ (1 / p) ≤
      (∑ i ∈ range (Module.finrank 𝕜 E), T.singularValues i ^ p) ^ (1 / p) * C := by sorry
