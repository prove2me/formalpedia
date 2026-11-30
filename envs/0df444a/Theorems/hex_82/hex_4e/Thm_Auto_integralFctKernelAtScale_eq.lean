-- Prove2me | Theorems.hex_82.hex_4e.Thm_Auto_integralFctKernelAtScale_eq
-- name    : Auto.integralFctKernelAtScale_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:55:57.718662+00:00
-- url     : https://prove2.me/theorems/824e89e1-512d-54f9-a141-43dd0f59045c
-- title:
--   Auto: integral Fct Kernel At Scale eq
-- statement:
--   Expand a nonzero dilation of `integralFctKernel` into its defining compact
--   scale integral.  This is the reusable scale/Fubini form of the kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1326-L1332
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1326-L1332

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

theorem Auto.integralFctKernelAtScale_eq
    (s : ℝ) (hs : s ≠ 0) (psi : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctKernelAtScale s psi u =
      ∫ t : ℝ in Set.Icc 1 2,
        aux_bf_realRescaled (s * t) psi (u 0) *
          aux_bf_realRescaled (s * t) psi (u 1) * t⁻¹ := by sorry
