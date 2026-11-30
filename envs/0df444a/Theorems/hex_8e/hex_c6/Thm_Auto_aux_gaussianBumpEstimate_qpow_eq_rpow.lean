-- Prove2me | Theorems.hex_8e.hex_c6.Thm_Auto_aux_gaussianBumpEstimate_qpow_eq_rpow
-- name    : Auto.aux_gaussianBumpEstimate_qpow_eq_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:15:31.152198+00:00
-- url     : https://prove2.me/theorems/8ec6a5fe-3330-57ce-ad21-cf3b8c5dc41d
-- title:
--   Auto: aux gaussian Bump Estimate qpow eq rpow
-- statement:
--   For `Auto.gaussianBumpEstimate`, this identifies the
--    natural-number power in the
--   Fourier normalization with the real power in `C_gaussianBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10706-L10714
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10706-L10714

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

theorem Auto.aux_gaussianBumpEstimate_qpow_eq_rpow (N : ℕ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N = Real.rpow (2 * Real.pi) (-(N : ℝ)) := by sorry
