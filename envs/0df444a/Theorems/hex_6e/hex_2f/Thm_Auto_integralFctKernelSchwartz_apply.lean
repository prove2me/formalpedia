-- Prove2me | Theorems.hex_6e.hex_2f.Thm_Auto_integralFctKernelSchwartz_apply
-- name    : Auto.integralFctKernelSchwartz_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:12:26.539454+00:00
-- url     : https://prove2.me/theorems/6e2f8a7a-29ad-4856-8294-9f144ec64228
-- title:
--   Auto: integral Fct Kernel Schwartz apply
-- statement:
--   The coercion of `integralFctKernelSchwartz` is the original physical
--   kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1892-L1915
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1892-L1915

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

theorem Auto.integralFctKernelSchwartz_apply (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    integralFctKernelSchwartz psi hsupp u = integralFctKernel (fun x => psi x) u := by sorry
