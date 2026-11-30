-- Prove2me | Theorems.hex_5b.hex_e2.Thm_Auto_aux_mean_profile_sSup_le
-- name    : Auto.aux_mean_profile_sSup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:21.418906+00:00
-- url     : https://prove2.me/theorems/5be25165-17b9-436e-9c21-a8e75afa7857
-- title:
--   Auto: aux mean profile s Sup le
-- statement:
--   Transfer a pointwise normalized derivative bound to its `L∞` profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15703-L15723
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15703-L15723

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

theorem Auto.aux_mean_profile_sSup_le (n : ℕ) (A : ℝ) (F : ℝ → ℂ)
    (h : ∀ xi : ℝ, ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n F xi‖ ≤ A) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ n *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) ≤ A := by sorry
