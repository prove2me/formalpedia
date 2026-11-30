-- Prove2me | Theorems.hex_d6.hex_4f.Thm_Auto_aux_mainAuxOne_rescaled_sequence_bound
-- name    : Auto.aux_mainAuxOne_rescaled_sequence_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:46.4414+00:00
-- url     : https://prove2.me/theorems/d64f0b87-24df-5e17-ade7-93b88bdc2802
-- title:
--   Auto: aux main Aux One rescaled sequence bound
-- statement:
--   The Auto construction uses the aux main Aux One rescaled sequence bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L493-L528
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L493-L528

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

theorem Auto.aux_mainAuxOne_rescaled_sequence_bound {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryHypotheses psi)
    (t : ℝ) (ht : t ∈ Set.Icc 1 2) (a : ℤ → ℝ) (ha : SpacedSequence a) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j y => aux_liftPlaneKernel
        (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j * t)
          (mul_pos (ha j).1 (lt_of_lt_of_le zero_lt_one ht.1)))) y) ≤
      ENNReal.ofReal (C_mainAuxOne n) := by sorry
