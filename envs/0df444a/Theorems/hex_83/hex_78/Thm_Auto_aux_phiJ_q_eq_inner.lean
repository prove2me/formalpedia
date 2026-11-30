-- Prove2me | Theorems.hex_83.hex_78.Thm_Auto_aux_phiJ_q_eq_inner
-- name    : Auto.aux_phiJ_q_eq_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:01:41.668055+00:00
-- url     : https://prove2.me/theorems/83781cfc-cd3c-5c51-95fb-21eb7b98cbf9
-- title:
--   Auto: aux phi J q eq inner
-- statement:
--   The Auto construction uses the aux phi J q eq inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1865-L1872
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1865-L1872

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

theorem Auto.aux_phiJ_q_eq_inner (theta p : ℝ → ℝ) (B : Set ℝ)
    (htheta_one : ∀ x ∈ B, theta x = 1) :
    Set.EqOn (aux_phiJ_q theta p) (fun x => √(2 - p x)) B := by sorry
