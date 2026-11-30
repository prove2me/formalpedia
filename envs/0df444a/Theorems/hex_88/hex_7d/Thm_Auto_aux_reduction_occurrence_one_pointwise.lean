-- Prove2me | Theorems.hex_88.hex_7d.Thm_Auto_aux_reduction_occurrence_one_pointwise
-- name    : Auto.aux_reduction_occurrence_one_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:59.986248+00:00
-- url     : https://prove2.me/theorems/887d255a-df01-5f99-8131-7fddbbb564b6
-- title:
--   Auto: aux reduction occurrence one pointwise
-- statement:
--   Positive-height rho domination for one rotated (`W 1`) kernel occurrence,
--   in the exact square-root coordinates of the two duplicated output slots.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2703-L2734
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2703-L2734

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

theorem Auto.aux_reduction_occurrence_one_pointwise {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (q : ReductionScaleTriple D.a)
    (j : ℤ) (w0 w1 p : ℝ) (hu : q.orientation = 1) :
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
      (scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
          ((W q.orientation (-w1 - p, w1 - p)).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
          ((W q.orientation (-w1 - p, w1 - p)).2)) ≤
      C_rhoKernelsReduction * (2 * Real.rpow 2 (-((h : ℝ) / 3))) *
        ((scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)) := by sorry
