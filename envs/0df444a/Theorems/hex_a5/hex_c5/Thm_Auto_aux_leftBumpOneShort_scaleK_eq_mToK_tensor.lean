-- Prove2me | Theorems.hex_a5.hex_c5.Thm_Auto_aux_leftBumpOneShort_scaleK_eq_mToK_tensor
-- name    : Auto.aux_leftBumpOneShort_scaleK_eq_mToK_tensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:32.660609+00:00
-- url     : https://prove2.me/theorems/a5c50988-6018-5181-b462-1377bf270c01
-- title:
--   Auto: aux left Bump One Short scale K eq m To K tensor
-- statement:
--   The Auto construction uses the aux left Bump One Short scale K eq m To K tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4918-L4930
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4918-L4930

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

theorem Auto.aux_leftBumpOneShort_scaleK_eq_mToK_tensor
    (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (t : ℝ) (ht : 0 < t) :
    aux_leftBumpOneShort_scaleK s psi t = fun z => t⁻¹ *
      mToK 1 (by omega)
        (fun y : RealVector 1 × RealVector 1 =>
          aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.1 0) *
            aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.2 0)) z := by sorry
