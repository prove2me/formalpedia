-- Prove2me | Theorems.hex_95.hex_a9.Thm_Auto_aux_mainAuxTwo_T_hyp
-- name    : Auto.aux_mainAuxTwo_T_hyp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:58.22415+00:00
-- url     : https://prove2.me/theorems/95a99c59-8d79-4e37-8246-7d5e3d908619
-- title:
--   Auto: aux main Aux Two T hyp
-- statement:
--   The Fourier support assumption for `psi` is stable under the logarithmic
--   derivative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3815-L3867
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3815-L3867

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_mainAuxTwo_T_hyp (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryTwoHypotheses psi) :
    aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_T (fun x : ℝ ↦ psi x)) := by sorry
