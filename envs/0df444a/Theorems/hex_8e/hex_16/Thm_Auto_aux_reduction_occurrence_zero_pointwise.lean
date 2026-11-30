-- Prove2me | Theorems.hex_8e.hex_16.Thm_Auto_aux_reduction_occurrence_zero_pointwise
-- name    : Auto.aux_reduction_occurrence_zero_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:00.436607+00:00
-- url     : https://prove2.me/theorems/8e1657f6-8b4d-5de6-88e4-5a9f8216b0cd
-- title:
--   Auto: aux reduction occurrence zero pointwise
-- statement:
--   Positive-height rho domination for one horizontal (`W 0`) kernel
--   occurrence, after expressing the diagonal translate in `(w₀,w₁)` coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2663-L2697
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2663-L2697

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_occurrence_zero_pointwise {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (q : ReductionScaleTriple D.a)
    (j : ℤ) (w0 w1 p : ℝ) (hu : q.orientation = 0) :
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
      (scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
          ((W q.orientation (-w1 - p, w1 - p)).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
          ((W q.orientation (-w1 - p, w1 - p)).2)) ≤
      C_rhoKernelsReduction * (2 * Real.rpow 2 (-((h : ℝ) / 3))) *
        ((scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) := by sorry
