-- Prove2me | Theorems.hex_a8.hex_ab.Thm_Auto_aux_thetaDecay_phi0
-- name    : Auto.aux_thetaDecay_phi0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:45.231762+00:00
-- url     : https://prove2.me/theorems/a8ab35a3-410b-5934-896b-5cbd2dc9c279
-- title:
--   Auto: aux theta Decay phi0
-- statement:
--   The Auto construction uses the aux theta Decay phi0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1856-L1906
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1856-L1906

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_thetaDecay_phi0 (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_one : 1 ≤ N) (hN_three : N ≤ 3) (u : ℝ) :
    |b.phi0 u| ≤ (2 : ℝ) ^ (N + 2) * C_uniPair * bracketBump u ^ N := by sorry
