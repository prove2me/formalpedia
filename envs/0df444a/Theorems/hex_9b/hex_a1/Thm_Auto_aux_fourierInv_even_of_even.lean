-- Prove2me | Theorems.hex_9b.hex_a1.Thm_Auto_aux_fourierInv_even_of_even
-- name    : Auto.aux_fourierInv_even_of_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:56.07083+00:00
-- url     : https://prove2.me/theorems/9ba133f6-960f-5b74-bcb7-7c1c7b2de68e
-- title:
--   Auto: aux fourier Inv even of even
-- statement:
--   An even real-valued Fourier profile has an even inverse Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L161-L171
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L161-L171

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

theorem Auto.aux_fourierInv_even_of_even (H : ℝ → ℂ)
    (heven : ∀ x : ℝ, H (-x) = H x) (x : ℝ) :
    FourierTransformInv.fourierInv H (-x) = FourierTransformInv.fourierInv H x := by sorry
