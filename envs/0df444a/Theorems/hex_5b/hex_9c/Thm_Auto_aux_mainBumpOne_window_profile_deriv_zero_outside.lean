-- Prove2me | Theorems.hex_5b.hex_9c.Thm_Auto_aux_mainBumpOne_window_profile_deriv_zero_outside
-- name    : Auto.aux_mainBumpOne_window_profile_deriv_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:05:38.16315+00:00
-- url     : https://prove2.me/theorems/5b9c7f12-6664-586a-969f-bb57b957af8f
-- title:
--   Auto: aux main Bump One window profile deriv zero outside
-- statement:
--   The Auto construction uses the aux main Bump One window profile deriv zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3280-L3295
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3280-L3295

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

theorem Auto.aux_mainBumpOne_window_profile_deriv_zero_outside
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow C_uniPair N_uniPair phi)
    (m : ℕ) (xi : ℝ) (hxi : xi ∉ Set.Icc (-1 : ℝ) 1) :
    iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) xi = 0 := by sorry
