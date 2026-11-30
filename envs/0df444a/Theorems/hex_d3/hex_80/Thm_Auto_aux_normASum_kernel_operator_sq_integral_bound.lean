-- Prove2me | Theorems.hex_d3.hex_80.Thm_Auto_aux_normASum_kernel_operator_sq_integral_bound
-- name    : Auto.aux_normASum_kernel_operator_sq_integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:37.872136+00:00
-- url     : https://prove2.me/theorems/d380e84c-e13f-5c63-9d54-a7ca7ea81c7c
-- title:
--   Auto: aux norm ASum kernel operator sq integral bound
-- statement:
--   The Auto construction uses the aux norm ASum kernel operator sq integral bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L310-L369
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L310-L369

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_normASum_kernel_operator_sq_integral_bound
    {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ)
    (hK0 : MemW0 K) (hK2 : MemLp K 2 volume)
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 volume) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      (∫ s : EuclideanSpace ℝ (Fin 1), chi (s 0) * K (x, s)) ^ 2) ≤
      (∫ s : ℝ, chi s ^ 2) * (∫ z, K z ^ 2) := by sorry
