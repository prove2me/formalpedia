-- Prove2me | Theorems.hex_7c.hex_39.Thm_Auto_aux_mainBumpTwo_phiThree_T_deriv_bound
-- name    : Auto.aux_mainBumpTwo_phiThree_T_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:07:10.517443+00:00
-- url     : https://prove2.me/theorems/7c399daf-a929-533d-9fbf-1f9381e04978
-- title:
--   Auto: aux main Bump Two phi Three T deriv bound
-- statement:
--   The Auto construction uses the aux main Bump Two phi Three T deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4107-L4122
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4107-L4122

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

theorem Auto.aux_mainBumpTwo_phiThree_T_deriv_bound (b : windowBasedBumpFunctions)
    (k : ℤ) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi‖ ≤
      C_absDerivFourierTPhiThreeLe 2 := by sorry
