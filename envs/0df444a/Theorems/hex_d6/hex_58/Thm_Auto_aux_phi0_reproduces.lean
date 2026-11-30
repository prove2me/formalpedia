-- Prove2me | Theorems.hex_d6.hex_58.Thm_Auto_aux_phi0_reproduces
-- name    : Auto.aux_phi0_reproduces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:22:05.463728+00:00
-- url     : https://prove2.me/theorems/d65819a2-dac5-41ca-b7a7-a2b886157561
-- title:
--   Auto: aux phi0 reproduces
-- statement:
--   The Auto construction uses the aux phi0 reproduces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1036-L1098
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1036-L1098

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

theorem Auto.aux_phi0_reproduces (b : windowBasedBumpFunctions) :
    aux_realConvolution (fun x : ℝ => b.phi0 x)
      (aux_realRescaled (1 / 4 : ℝ) (fun x : ℝ => b.phi0 x)) =
      fun x => b.phi0 x := by sorry
