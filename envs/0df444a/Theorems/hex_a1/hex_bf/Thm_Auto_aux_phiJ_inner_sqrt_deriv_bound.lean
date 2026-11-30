-- Prove2me | Theorems.hex_a1.hex_bf.Thm_Auto_aux_phiJ_inner_sqrt_deriv_bound
-- name    : Auto.aux_phiJ_inner_sqrt_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:41:19.348339+00:00
-- url     : https://prove2.me/theorems/a1bf6cde-4e16-5635-ac8e-5203a854e4b0
-- title:
--   Auto: aux phi J inner sqrt deriv bound
-- statement:
--   The Auto construction uses the aux phi J inner sqrt deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2003-L2054
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2003-L2054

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

theorem Auto.aux_phiJ_inner_sqrt_deriv_bound
    (p : ℝ → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_le_one : ∀ x, p x ≤ 1)
    (hp_deriv : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m p x| ≤ 1)
    (m : ℕ) (hm : m < 3) (x : ℝ) :
    |iteratedDeriv m (fun y => √(2 - p y)) x| ≤ 2 := by sorry
