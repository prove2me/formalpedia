-- Prove2me | Theorems.hex_aa.hex_03.Thm_Auto_aux_fourier_re_fourierInv_of_real_even
-- name    : Auto.aux_fourier_re_fourierInv_of_real_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:08.834406+00:00
-- url     : https://prove2.me/theorems/aa035ae7-3bb3-498c-af40-8da5513fc5ed
-- title:
--   Auto: aux fourier re fourier Inv of real even
-- statement:
--   For `existsUniversalPair`, Fourier inversion preserves a real-even compact smooth
--   frequency profile after taking the real part of its inverse transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L117-L158
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L117-L158

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_fourier_re_fourierInv_of_real_even
    (f : ℝ → ℂ) (hcont : Continuous f) (hint : Integrable f)
    (hinvint : Integrable (FourierTransformInv.fourierInv f))
    (hreal : ∀ xi : ℝ, ∃ r : ℝ, f xi = r)
    (heven : ∀ xi : ℝ, f (-xi) = f xi) (xi : ℝ) :
    FourierTransform.fourier
      (fun q => ((FourierTransformInv.fourierInv f q).re : ℂ)) xi = f xi := by sorry
