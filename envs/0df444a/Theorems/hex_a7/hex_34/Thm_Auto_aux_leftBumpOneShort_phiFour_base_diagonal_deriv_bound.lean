-- Prove2me | Theorems.hex_a7.hex_34.Thm_Auto_aux_leftBumpOneShort_phiFour_base_diagonal_deriv_bound
-- name    : Auto.aux_leftBumpOneShort_phiFour_base_diagonal_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:24.113135+00:00
-- url     : https://prove2.me/theorems/a734dcd2-b95c-5363-8892-95154411b1be
-- title:
--   Auto: aux left Bump One Short phi Four base diagonal deriv bound
-- statement:
--   The Auto construction uses the aux left Bump One Short phi Four base diagonal deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6385-L6414
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6385-L6414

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

theorem Auto.aux_leftBumpOneShort_phiFour_base_diagonal_deriv_bound
    (b : windowBasedBumpFunctions) (k : ℤ) (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane =>
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤
      (2 : ℝ) ^ (2 * k) * (8 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2) := by sorry
