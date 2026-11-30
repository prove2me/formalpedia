-- Prove2me | Theorems.hex_76.hex_66.Thm_Auto_aux_char_partial_sum_eq_rescaled
-- name    : Auto.aux_char_partial_sum_eq_rescaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:15.478977+00:00
-- url     : https://prove2.me/theorems/7666453c-7918-544c-9497-7611fdaf5b78
-- title:
--   Auto: aux char partial sum eq rescaled
-- statement:
--   The Auto construction uses the aux char partial sum eq rescaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L530-L559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L530-L559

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

theorem Auto.aux_char_partial_sum_eq_rescaled (b : windowBasedBumpFunctions) (N : ℕ)
    (hN : 1 ≤ N) :
    (fun x ↦
      aux_realConvolution (aux_indicator (Set.Icc 0 1)) (fun y ↦ b.phi0 y) x +
        aux_integerIntervalSum
          (fun ell ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
            (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)))
          (-(N : ℤ)) (-1) x) =
      aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_realRescaled ((2 : ℝ) ^ (-(N : ℤ))) (fun y ↦ b.phi0 y)) := by sorry
