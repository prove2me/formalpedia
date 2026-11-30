-- Prove2me | Theorems.hex_ac.hex_cf.Thm_SYK_MatrixAnalysis_schatten_comp_left_le
-- name    : SYK.MatrixAnalysis.schatten_comp_left_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:38.680701+00:00
-- url     : https://prove2.me/theorems/accf1e8c-af2f-532e-a02f-e8cca20fbda0
-- title:
--   Matrix Analysis: schatten comp left le
-- statement:
--   The Matrix Analysis construction uses the schatten comp left le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L768-L777
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L768-L777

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

theorem SYK.MatrixAnalysis.schatten_comp_left_le (T S : E →ₗ[𝕜] E) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ v, ‖T v‖ ≤ C * ‖v‖) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ range (Module.finrank 𝕜 E), (T ∘ₗ S).singularValues i ^ p) ^ (1 / p) ≤
      C * (∑ i ∈ range (Module.finrank 𝕜 E), S.singularValues i ^ p) ^ (1 / p) := by sorry
