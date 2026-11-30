-- Prove2me | Theorems.hex_67.hex_67.Thm_Auto_aux_mainAuxTwo_dyadic
-- name    : Auto.aux_mainAuxTwo_dyadic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:22.962693+00:00
-- url     : https://prove2.me/theorems/6767cee2-eb30-5265-a8b1-f66ee9bf7e6c
-- title:
--   Auto: aux main Aux Two dyadic
-- statement:
--   The first auxiliary estimate, together with `bootstrap`, gives the dyadic
--   variation estimate required by the short-long reduction.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3745-L3781
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3745-L3781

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

theorem Auto.aux_mainAuxTwo_dyadic {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryTwoHypotheses psi)
    (f : ReductionNormalizedTuple n) :
    aux_dyadicVariationBound (4 * C_mainAuxOne n) (fun x ↦ psi x) f.1 := by sorry
