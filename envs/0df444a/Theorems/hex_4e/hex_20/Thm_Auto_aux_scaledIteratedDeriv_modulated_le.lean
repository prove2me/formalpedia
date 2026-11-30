-- Prove2me | Theorems.hex_4e.hex_20.Thm_Auto_aux_scaledIteratedDeriv_modulated_le
-- name    : Auto.aux_scaledIteratedDeriv_modulated_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:24.703083+00:00
-- url     : https://prove2.me/theorems/4e20a392-2a61-4712-bc5b-3831c13befeb
-- title:
--   Auto: aux scaled Iterated Deriv modulated le
-- statement:
--   For `Auto.meanValueBumpEstimate` and `meanValueBumpEstimate`,
--    this is the
--   weighted Leibniz estimate for the scaled highest derivative of the frequency-side translated
--   difference on the support interval.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5015-L5121
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5015-L5121

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_scaledIteratedDeriv_modulated_le (N : ℕ) (rhoHat : ℝ → ℂ)
    (hrhoHat : ContDiff ℝ N rhoHat) (hrhoHatSupport : HasCompactSupport rhoHat)
    (xi y : ℝ) (hxi : |xi| ≤ 1) (hsmall : 2 * Real.pi * |y| ≤ 1) :
    (2 * Real.pi)⁻¹ ^ N *
        ‖iteratedDeriv N
          (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) xi‖ ≤
      (1 + (2 * Real.pi)⁻¹) ^ N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu rhoHat u‖)) N *
        (2 * Real.pi * |y|) := by sorry
