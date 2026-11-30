-- Prove2me | Theorems.hex_4e.hex_1e.Thm_Auto_aux_phiJ_q_zero_outside
-- name    : Auto.aux_phiJ_q_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:03:11.366812+00:00
-- url     : https://prove2.me/theorems/4e1e0367-5489-584c-a296-0f5b7b566e2d
-- title:
--   Auto: aux phi J q zero outside
-- statement:
--   The Auto construction uses the aux phi J q zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1914-L1921
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1914-L1921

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

theorem Auto.aux_phiJ_q_zero_outside
    (A K : Set ℝ) (theta p : ℝ → ℝ)
    (hAK : A ⊆ K) (htheta_zero : ∀ x ∉ K, theta x = 0)
    (hp_off : ∀ x ∉ A, p x = 0) (x : ℝ) (hx : x ∉ K) :
    aux_phiJ_q theta p x = 0 := by sorry
