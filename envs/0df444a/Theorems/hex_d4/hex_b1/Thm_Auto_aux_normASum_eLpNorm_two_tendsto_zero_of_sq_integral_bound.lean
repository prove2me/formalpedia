-- Prove2me | Theorems.hex_d4.hex_b1.Thm_Auto_aux_normASum_eLpNorm_two_tendsto_zero_of_sq_integral_bound
-- name    : Auto.aux_normASum_eLpNorm_two_tendsto_zero_of_sq_integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:25.630139+00:00
-- url     : https://prove2.me/theorems/d4b1881d-2983-4533-a0ad-da3eb171a7a1
-- title:
--   Auto: aux norm ASum e Lp Norm two tendsto zero of sq integral bound
-- statement:
--   The Auto construction uses the aux norm ASum e Lp Norm two tendsto zero of sq integral bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L380-L407
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L380-L407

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

theorem Auto.aux_normASum_eLpNorm_two_tendsto_zero_of_sq_integral_bound
    {ι : Type*} {l : Filter ι} {n : ℕ}
    (chi : ι → ℝ → ℝ) (A : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hchi : ∀ i, MemLp (chi i) 2 volume)
    (hA : ∀ i, MemLp (A i) 2 volume) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i, (∫ x : EuclideanSpace ℝ (Fin n), A i x ^ 2) ≤
      C * ∫ x : ℝ, chi i x ^ 2)
    (htend : Tendsto (fun i => eLpNorm (chi i) 2 volume) l (nhds 0)) :
    Tendsto (fun i => eLpNorm (A i) 2 volume) l (nhds 0) := by sorry
