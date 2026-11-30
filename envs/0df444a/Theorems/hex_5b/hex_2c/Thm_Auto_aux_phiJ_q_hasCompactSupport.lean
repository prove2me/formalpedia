-- Prove2me | Theorems.hex_5b.hex_2c.Thm_Auto_aux_phiJ_q_hasCompactSupport
-- name    : Auto.aux_phiJ_q_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:38:40.396047+00:00
-- url     : https://prove2.me/theorems/5b2c86b5-1981-4286-8dcb-9bae3d46b8f7
-- title:
--   Auto: aux phi J q has Compact Support
-- statement:
--   The Auto construction uses the aux phi J q has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1923-L1930
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1923-L1930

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

theorem Auto.aux_phiJ_q_hasCompactSupport
    (A K : Set ℝ) (theta p : ℝ → ℝ)
    (hKcompact : IsCompact K) (hAK : A ⊆ K)
    (htheta_zero : ∀ x ∉ K, theta x = 0)
    (hp_off : ∀ x ∉ A, p x = 0) :
    HasCompactSupport (aux_phiJ_q theta p) := by sorry
