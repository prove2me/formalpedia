-- Prove2me | Theorems.hex_79.hex_aa.Thm_Auto_aux_integralFct_fourier_zero_outside_band
-- name    : Auto.aux_integralFct_fourier_zero_outside_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:31.989171+00:00
-- url     : https://prove2.me/theorems/79aae420-edf8-4cfd-af95-670ca5377fca
-- title:
--   Auto: aux integral Fct fourier zero outside band
-- statement:
--   A coordinate outside the scaled band forces the corresponding Fourier factor
--   to vanish in the support proof of `integralFct` (Lemma
--   `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1456-L1476
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1456-L1476

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_integralFct_fourier_zero_outside_band
    (psi : SchwartzMap ℝ ℝ)
    (hpsi : Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (ell : ℤ) (t : ℝ) (ht : t ∈ Set.Icc 1 2) (x : ℝ)
    (hx : x ∉ aux_integralFctBand ell) :
    FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))
      (((2 : ℝ) ^ ell) * t * x) = 0 := by sorry
