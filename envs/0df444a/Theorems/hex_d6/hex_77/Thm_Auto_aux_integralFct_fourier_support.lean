-- Prove2me | Theorems.hex_d6.hex_77.Thm_Auto_aux_integralFct_fourier_support
-- name    : Auto.aux_integralFct_fourier_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:26.835275+00:00
-- url     : https://prove2.me/theorems/d6775261-31a2-44a6-8e62-f1d81b82610a
-- title:
--   Auto: aux integral Fct fourier support
-- statement:
--   The Fourier-support inclusion in the first part of the conclusion of
--   `integralFct` (Lemma `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1921-L1983
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1921-L1983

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

theorem Auto.aux_integralFct_fourier_support
    (psi : SchwartzMap ℝ ℝ)
    (hpsi : Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (ell : ℤ) :
    Function.support (FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u : ℂ))) ⊆
      aux_productSet (aux_integralFctBand ell) := by sorry
