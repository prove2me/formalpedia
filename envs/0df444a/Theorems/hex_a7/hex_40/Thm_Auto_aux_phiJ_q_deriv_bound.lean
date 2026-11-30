-- Prove2me | Theorems.hex_a7.hex_40.Thm_Auto_aux_phiJ_q_deriv_bound
-- name    : Auto.aux_phiJ_q_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:45:22.477048+00:00
-- url     : https://prove2.me/theorems/a7405f92-964a-582f-81ab-4772ffc8ce1b
-- title:
--   Auto: aux phi J q deriv bound
-- statement:
--   The Auto construction uses the aux phi J q deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2075-L2106
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2075-L2106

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

theorem Auto.aux_phiJ_q_deriv_bound
    (A B : Set ℝ) (theta p : ℝ → ℝ) (C : ℝ)
    (hAclosed : IsClosed A) (hAB : A ⊆ interior B)
    (htheta_one : ∀ x ∈ B, theta x = 1)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_le_one : ∀ x, p x ≤ 1)
    (htheta_deriv : ∀ m : ℕ, m < 3 → ∀ x,
      |iteratedDeriv m theta x| ≤ (2 : ℝ) ^ (5 * m + 1) * C)
    (hp_deriv : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m p x| ≤ 1)
    (hC : 1 ≤ C) (m : ℕ) (hm : m < 3) (x : ℝ) :
    |iteratedDeriv m (aux_phiJ_q theta p) x| ≤ (2 : ℝ) ^ 12 * C := by sorry
