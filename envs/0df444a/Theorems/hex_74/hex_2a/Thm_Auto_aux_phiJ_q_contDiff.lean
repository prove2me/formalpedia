-- Prove2me | Theorems.hex_74.hex_2a.Thm_Auto_aux_phiJ_q_contDiff
-- name    : Auto.aux_phiJ_q_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:52.616843+00:00
-- url     : https://prove2.me/theorems/742a9f57-153b-55f4-8f51-33bfd5494b3d
-- title:
--   Auto: aux phi J q cont Diff
-- statement:
--   The Auto construction uses the aux phi J q cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1886-L1912
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1886-L1912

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

theorem Auto.aux_phiJ_q_contDiff
    (A B : Set ℝ) (theta p : ℝ → ℝ)
    (htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hAclosed : IsClosed A)
    (hAB : A ⊆ interior B)
    (htheta_one : ∀ x ∈ B, theta x = 1)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0)
    (hp_le_one : ∀ x, p x ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_phiJ_q theta p) := by sorry
