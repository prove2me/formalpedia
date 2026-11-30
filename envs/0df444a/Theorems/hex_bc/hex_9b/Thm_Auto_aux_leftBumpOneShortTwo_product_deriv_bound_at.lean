-- Prove2me | Theorems.hex_bc.hex_9b.Thm_Auto_aux_leftBumpOneShortTwo_product_deriv_bound_at
-- name    : Auto.aux_leftBumpOneShortTwo_product_deriv_bound_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:20.393668+00:00
-- url     : https://prove2.me/theorems/bc9b1cdb-b882-5754-94b7-95dadc046cba
-- title:
--   Auto: aux left Bump One Short Two product deriv bound at
-- statement:
--   The Auto construction uses the aux left Bump One Short Two product deriv bound at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7124-L7162
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7124-L7162

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOneShortTwo_product_deriv_bound_at
    (p q : ℝ → ℂ) (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (x : ℝ)
    (hpbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i p x‖ ≤ A)
    (hqbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i q x‖ ≤ B) :
    ∀ m : ℕ, m ≤ 2 →
      ‖iteratedDeriv m (p * q) x‖ ≤ (2 : ℝ) ^ m * A * B := by sorry
