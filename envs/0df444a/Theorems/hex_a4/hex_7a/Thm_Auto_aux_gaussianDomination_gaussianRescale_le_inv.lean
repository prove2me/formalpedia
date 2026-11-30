-- Prove2me | Theorems.hex_a4.hex_7a.Thm_Auto_aux_gaussianDomination_gaussianRescale_le_inv
-- name    : Auto.aux_gaussianDomination_gaussianRescale_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:48.529419+00:00
-- url     : https://prove2.me/theorems/a47a808f-3b68-52dd-991b-187f3fde62b7
-- title:
--   Auto: aux gaussian Domination gaussian Rescale le inv
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    bounds a rescaled Gaussian
--   by the reciprocal of its positive scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6366-L6372
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6366-L6372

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

theorem Auto.aux_gaussianDomination_gaussianRescale_le_inv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussianRescale t x ≤ t⁻¹ := by sorry
