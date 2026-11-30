-- Prove2me | Theorems.hex_7e.hex_92.Thm_Auto_aux_diagonalSquareRoot_inverseFourier_sub
-- name    : Auto.aux_diagonalSquareRoot_inverseFourier_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:53.928301+00:00
-- url     : https://prove2.me/theorems/7e92bdeb-5dec-4434-8eec-4348a025dab5
-- title:
--   Auto: aux diagonal Square Root inverse Fourier sub
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is the integrable linearity of the inverse Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8014-L8030
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8014-L8030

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

theorem Auto.aux_diagonalSquareRoot_inverseFourier_sub (f g : ℝ → ℂ) (hf : Integrable f)
    (hg : Integrable g) (x : ℝ) :
    FourierTransformInv.fourierInv (fun ξ : ℝ => f ξ - g ξ) x =
      FourierTransformInv.fourierInv f x - FourierTransformInv.fourierInv g x := by sorry
