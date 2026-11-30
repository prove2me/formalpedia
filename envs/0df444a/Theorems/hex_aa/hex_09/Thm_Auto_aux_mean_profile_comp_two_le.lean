-- Prove2me | Theorems.hex_aa.hex_09.Thm_Auto_aux_mean_profile_comp_two_le
-- name    : Auto.aux_mean_profile_comp_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:34.397631+00:00
-- url     : https://prove2.me/theorems/aa090b06-35f6-404a-8a6e-62bcea252e30
-- title:
--   Auto: aux mean profile comp two le
-- statement:
--   Rescaling by `2` multiplies the normalized `L∞` derivative profile by at most `2^n`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15921-L15947
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15921-L15947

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

theorem Auto.aux_mean_profile_comp_two_le (n : ℕ) (F : ℝ → ℂ)
    (hF : ContDiff ℝ n F) (hFcompact : HasCompactSupport F) (A : ℝ)
    (h : ((2 * Real.pi)⁻¹ : ℝ) ^ n *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) ≤ A) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ n *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n (fun xi : ℝ => F (2 * xi)) xi‖) ≤
        (2 : ℝ) ^ n * A := by sorry
