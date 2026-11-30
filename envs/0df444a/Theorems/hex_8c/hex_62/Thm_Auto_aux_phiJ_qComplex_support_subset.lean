-- Prove2me | Theorems.hex_8c.hex_62.Thm_Auto_aux_phiJ_qComplex_support_subset
-- name    : Auto.aux_phiJ_qComplex_support_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:46:00.434697+00:00
-- url     : https://prove2.me/theorems/8c627933-d6b1-5f0b-95b5-f4eb30f17c4e
-- title:
--   Auto: aux phi J q Complex support subset
-- statement:
--   The Auto construction uses the aux phi J q Complex support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2115-L2122
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2115-L2122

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

theorem Auto.aux_phiJ_qComplex_support_subset (q : ℝ → ℝ) (K : Set ℝ)
    (hq : Function.support q ⊆ K) :
    Function.support (aux_phiJ_qComplex q) ⊆ K := by sorry
