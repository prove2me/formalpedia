-- Prove2me | Theorems.hex_b1.hex_10.Thm_Auto_aux_leftBump_psi_fourier
-- name    : Auto.aux_leftBump_psi_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:00.71505+00:00
-- url     : https://prove2.me/theorems/b1104f88-ea85-4674-b53f-f2a08ac8c063
-- title:
--   Auto: aux left Bump psi fourier
-- statement:
--   The Auto construction uses the aux left Bump psi fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4474-L4484
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4474-L4484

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

theorem Auto.aux_leftBump_psi_fourier (b : windowBasedBumpFunctions) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_leftBump_psi b x : ℂ)) xi =
      ((((2 : ℝ) ^ 14 * C_uniPair)⁻¹ : ℝ) : ℂ) *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi := by sorry
