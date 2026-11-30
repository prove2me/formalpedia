-- Prove2me | Theorems.hex_a2.hex_85.Thm_Auto_aux_integralFctKernelAtScale_eq
-- name    : Auto.aux_integralFctKernelAtScale_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:15:18.403045+00:00
-- url     : https://prove2.me/theorems/a2850089-0598-5082-90b2-152a19bfd6f4
-- title:
--   Auto: aux integral Fct Kernel At Scale eq
-- statement:
--   Rewriting the scaled kernel as the corresponding integral of one-dimensional
--   dilations, used in the positivity and Fourier-support parts of `integralFct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1307-L1320
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1307-L1320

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

theorem Auto.aux_integralFctKernelAtScale_eq
    (s : ℝ) (hs : s ≠ 0) (psi : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctKernelAtScale s psi u =
      ∫ t : ℝ in Set.Icc 1 2,
        aux_bf_realRescaled (s * t) psi (u 0) *
          aux_bf_realRescaled (s * t) psi (u 1) * t⁻¹ := by sorry
