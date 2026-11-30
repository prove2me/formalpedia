-- Prove2me | Theorems.hex_51.hex_8b.Thm_Auto_aux_char_convolution_integer_sum_eq
-- name    : Auto.aux_char_convolution_integer_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:58:29.285156+00:00
-- url     : https://prove2.me/theorems/518b3f57-9418-5072-9dd4-059065dc4d64
-- title:
--   Auto: aux char convolution integer sum eq
-- statement:
--   The Auto construction uses the aux char convolution integer sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L477-L513
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L477-L513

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

theorem Auto.aux_char_convolution_integer_sum_eq (b : windowBasedBumpFunctions)
    (a c : ℤ) :
    aux_integerIntervalSum
      (fun ell ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b))) a c =
      aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_integerIntervalSum
          (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell)
            (windowBasedBumpFunctions.theta b)) a c) := by sorry
