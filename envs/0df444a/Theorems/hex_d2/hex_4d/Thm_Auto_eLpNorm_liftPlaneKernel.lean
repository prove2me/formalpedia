-- Prove2me | Theorems.hex_d2.hex_4d.Thm_Auto_eLpNorm_liftPlaneKernel
-- name    : Auto.eLpNorm_liftPlaneKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:25:58.76443+00:00
-- url     : https://prove2.me/theorems/d24d107a-4da6-59a3-9c82-f13fdc73293d
-- title:
--   Auto: e Lp Norm lift Plane Kernel
-- statement:
--   The Auto construction uses the e Lp Norm lift Plane Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L463-L467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L463-L467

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

theorem Auto.eLpNorm_liftPlaneKernel (M : RealPlane → ℝ) (hM : MemW0 M) :
    eLpNorm (aux_liftPlaneKernel M) 1 volume = eLpNorm M 1 volume := by sorry
