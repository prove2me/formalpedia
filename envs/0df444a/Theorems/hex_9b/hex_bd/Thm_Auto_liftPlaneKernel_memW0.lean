-- Prove2me | Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
-- name    : Auto.liftPlaneKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:43.252067+00:00
-- url     : https://prove2.me/theorems/9bbd9305-aae9-5210-a742-49acef074101
-- title:
--   Auto: lift Plane Kernel mem W0
-- statement:
--   The Auto construction uses the lift Plane Kernel mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L530-L540
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L530-L540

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

theorem Auto.liftPlaneKernel_memW0 (M : RealPlane → ℝ) (hM : MemW0 M) :
    MemW0 (aux_liftPlaneKernel M) := by sorry
