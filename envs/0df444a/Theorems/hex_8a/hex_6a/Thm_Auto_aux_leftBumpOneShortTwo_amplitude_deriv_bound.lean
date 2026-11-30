-- Prove2me | Theorems.hex_8a.hex_6a.Thm_Auto_aux_leftBumpOneShortTwo_amplitude_deriv_bound
-- name    : Auto.aux_leftBumpOneShortTwo_amplitude_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:06.909083+00:00
-- url     : https://prove2.me/theorems/8a6a0da1-7927-4c63-8944-3007333cd096
-- title:
--   Auto: aux left Bump One Short Two amplitude deriv bound
-- statement:
--   The Auto construction uses the aux left Bump One Short Two amplitude deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7370-L7471
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7370-L7471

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

theorem Auto.aux_leftBumpOneShortTwo_amplitude_deriv_bound
    (b : windowBasedBumpFunctions) (k : ℤ)
    (hk : k ≤ -1) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_leftBumpOneShortTwo_amplitude b k) xi‖ ≤
      64 * ((2 : ℝ) ^ 14 * C_uniPair) := by sorry
