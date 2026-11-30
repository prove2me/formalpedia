-- Prove2me | Theorems.hex_a4.hex_ef.Thm_Auto_aux_nonWhitneyCorrection_eq_tensor_form
-- name    : Auto.aux_nonWhitneyCorrection_eq_tensor_form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:45.765695+00:00
-- url     : https://prove2.me/theorems/a4ef408e-0b66-5a26-a092-01d08e99217a
-- title:
--   Auto: aux non Whitney Correction eq tensor form
-- statement:
--   The Auto construction uses the aux non Whitney Correction eq tensor form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2800-L2809
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2800-L2809

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_nonWhitneyCorrection_eq_tensor_form
    (phi0 phi1 : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) (j : ℤ) :
    aux_nonWhitneyCorrection phi0 phi1 a j =
      fun v =>
        tensorSquare (fun x => aux_windowRescale phi0 (a (j - 1)) x -
          aux_windowRescale phi1 (a j) x) v -
        (tensorSquare (aux_windowRescale phi0 (a (j - 1))) v -
          tensorSquare (aux_windowRescale phi0 (a j)) v) := by sorry
