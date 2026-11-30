-- Prove2me | Theorems.hex_70.hex_bb.Thm_Auto_aux_mainBumpOneLongOne_window_profile_deriv_bound
-- name    : Auto.aux_mainBumpOneLongOne_window_profile_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:00.715475+00:00
-- url     : https://prove2.me/theorems/70bb8bee-8cbd-504e-af11-66f36fcabc22
-- title:
--   Auto: aux main Bump One Long One window profile deriv bound
-- statement:
--   The Auto construction uses the aux main Bump One Long One window profile deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1988-L2011
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1988-L2011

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

theorem Auto.aux_mainBumpOneLongOne_window_profile_deriv_bound (c : ℝ) (N : ℕ)
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow c N phi)
    (m : ℕ) (hm : m ≤ N) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) xi‖ ≤ c := by sorry
