-- Prove2me | Theorems.hex_68.hex_4a.Thm_Auto_planeRescale_integralFctKernel_eq
-- name    : Auto.planeRescale_integralFctKernel_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:25:59.384168+00:00
-- url     : https://prove2.me/theorems/684a7a93-c251-501f-824a-72dc8e24164f
-- title:
--   Auto: plane Rescale integral Fct Kernel eq
-- statement:
--   In plane coordinates, the normalized rescaling of `integralFctKernel` is
--   the two-dimensional rescaling used by the integral-kernel estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3762-L3769
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3762-L3769

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.planeRescale_integralFctKernel_eq
    (s : ℝ) (psi : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    aux_planeRescale s
      (fun v : RealPlane => integralFctKernel psi (WithLp.toLp 2 ![v.1, v.2]))
      (u 0, u 1) =
      aux_integralFctKernelAtScale s psi u := by sorry
