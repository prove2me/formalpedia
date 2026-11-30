-- Prove2me | Theorems.hex_8f.hex_c3.Thm_Auto_aux_thetaPrimitive_tilde_decay_N
-- name    : Auto.aux_thetaPrimitive_tilde_decay_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:55.097131+00:00
-- url     : https://prove2.me/theorems/8fc3501f-eb41-52c5-b01b-eb26acbc1be3
-- title:
--   Auto: aux theta Primitive tilde decay N
-- statement:
--   The Auto construction uses the aux theta Primitive tilde decay N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4246-L4254
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4246-L4254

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

theorem Auto.aux_thetaPrimitive_tilde_decay_N (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) (u : ℝ) :
    |windowBasedBumpFunctions.thetaTilde b u| ≤
      C_thetaPrimitive N * bracketBump u ^ N := by sorry
