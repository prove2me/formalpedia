-- Prove2me | Theorems.hex_5b.hex_b5.Thm_Auto_aux_integralFctFourierKernelSchwartz_apply
-- name    : Auto.aux_integralFctFourierKernelSchwartz_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:57.814176+00:00
-- url     : https://prove2.me/theorems/5bb5b910-1ad1-4a80-9f8e-e86a551ad8d2
-- title:
--   Auto: aux integral Fct Fourier Kernel Schwartz apply
-- statement:
--   The Auto construction uses the aux integral Fct Fourier Kernel Schwartz apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1763-L1769
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1763-L1769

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

theorem Auto.aux_integralFctFourierKernelSchwartz_apply (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctFourierKernelSchwartz psi hsupp u =
      aux_integralFctFourierKernel psi u := by sorry
