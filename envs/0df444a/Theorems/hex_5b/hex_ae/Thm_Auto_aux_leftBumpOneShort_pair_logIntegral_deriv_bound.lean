-- Prove2me | Theorems.hex_5b.hex_ae.Thm_Auto_aux_leftBumpOneShort_pair_logIntegral_deriv_bound
-- name    : Auto.aux_leftBumpOneShort_pair_logIntegral_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:03.835128+00:00
-- url     : https://prove2.me/theorems/5baeed1e-00eb-5d2d-9928-ea09590a282e
-- title:
--   Auto: aux left Bump One Short pair log Integral deriv bound
-- statement:
--   The Auto construction uses the aux left Bump One Short pair log Integral deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6224-L6316
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6224-L6316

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

theorem Auto.aux_leftBumpOneShort_pair_logIntegral_deriv_bound
    (q : ℝ → ℂ) (hq : ContDiff ℝ 2 q) (C : ℝ) (hC : 0 ≤ C)
    (hqbound : ∀ m : ℕ, m ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv m q x‖ ≤ C) :
    ∀ m : ℕ, m < 3 → ∀ x : ℝ,
      ‖iteratedDeriv m (fun z : ℝ =>
        ∫ t : ℝ in Icc (1 : ℝ) 2,
          q (t * z) * q (-(t * z)) * ((t⁻¹ : ℝ) : ℂ)) x‖ ≤ 8 * C ^ 2 := by sorry
