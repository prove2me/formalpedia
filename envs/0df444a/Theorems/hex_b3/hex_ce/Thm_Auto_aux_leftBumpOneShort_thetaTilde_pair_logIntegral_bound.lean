-- Prove2me | Theorems.hex_b3.hex_ce.Thm_Auto_aux_leftBumpOneShort_thetaTilde_pair_logIntegral_bound
-- name    : Auto.aux_leftBumpOneShort_thetaTilde_pair_logIntegral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:16.809962+00:00
-- url     : https://prove2.me/theorems/b3ce9012-b6cf-5414-80f9-f947cd256b5a
-- title:
--   Auto: aux left Bump One Short theta Tilde pair log Integral bound
-- statement:
--   The Auto construction uses the aux left Bump One Short theta Tilde pair log Integral bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6333-L6349
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6333-L6349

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

theorem Auto.aux_leftBumpOneShort_thetaTilde_pair_logIntegral_bound
    (b : windowBasedBumpFunctions) (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2,
      FourierTransform.fourier
        (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) (t * x) *
        FourierTransform.fourier
          (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) (-(t * x)) *
          ((t⁻¹ : ℝ) : ℂ)) z‖ ≤
      8 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 := by sorry
