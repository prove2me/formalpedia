-- Prove2me | Theorems.hex_d9.hex_82.Thm_Auto_aux_reduction_rho_occurrence_of_loss
-- name    : Auto.aux_reduction_rho_occurrence_of_loss
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:10.002134+00:00
-- url     : https://prove2.me/theorems/d98201c2-fe59-5738-87a0-7865e100fb6b
-- title:
--   Auto: aux reduction rho occurrence of loss
-- statement:
--   The common analytic core of the two positive-height occurrence bounds.
--   The supplied loss estimate has already lowered the two kernel bumps from
--   `3/2` to `7/6`; this lemma only combines it with rho domination.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2512-L2657
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2512-L2657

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

theorem Auto.aux_reduction_rho_occurrence_of_loss {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (j : ℤ)
    (t0 t1 x0 x1 w0 p : ℝ) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hloss :
      min 1 (((2 : ℝ) ^ h * D.a j)⁻¹ * |p|) *
          scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 x1 ≤
        2 * Real.rpow 2 (-((h : ℝ) / 3)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) :
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
        (scaledBracketBumpReal (3 / 2 : ℝ) t0 x0 *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 x1) ≤
      C_rhoKernelsReduction * (2 * Real.rpow 2 (-((h : ℝ) / 3))) *
        ((scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 x0 *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 x1) := by sorry
