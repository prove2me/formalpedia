-- Prove2me | Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
-- name    : Auto.aux_standardBumpComplex_fourier_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:28:58.231714+00:00
-- url     : https://prove2.me/theorems/699c96bf-fbb2-54a3-aaa7-678397bcd167
-- title:
--   Auto: aux standard Bump Complex fourier cont Diff
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   uses the polynomial moment bounds to establish the qualitative smoothness of the Fourier-side
--   standard bump.  The separate finite-density argument supplies the manuscript's sharp constants.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3388-L3393
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3388-L3393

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

theorem Auto.aux_standardBumpComplex_fourier_contDiff :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) := by sorry
