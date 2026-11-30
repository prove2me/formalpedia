-- Prove2me | Theorems.hex_5c.hex_85.Thm_Auto_aux_mainBumpOneLongOne_fourier_sub_of_integrable
-- name    : Auto.aux_mainBumpOneLongOne_fourier_sub_of_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:01.435141+00:00
-- url     : https://prove2.me/theorems/5c85c08e-c4c9-5033-af9c-b8360030f158
-- title:
--   Auto: aux main Bump One Long One fourier sub of integrable
-- statement:
--   The Auto construction uses the aux main Bump One Long One fourier sub of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1942-L1973
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1942-L1973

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

theorem Auto.aux_mainBumpOneLongOne_fourier_sub_of_integrable (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (g x : ℂ)) xi := by sorry
