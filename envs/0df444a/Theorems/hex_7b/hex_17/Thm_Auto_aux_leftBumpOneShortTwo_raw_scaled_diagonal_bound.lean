-- Prove2me | Theorems.hex_7b.hex_17.Thm_Auto_aux_leftBumpOneShortTwo_raw_scaled_diagonal_bound
-- name    : Auto.aux_leftBumpOneShortTwo_raw_scaled_diagonal_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:12.795642+00:00
-- url     : https://prove2.me/theorems/7b17b3ea-7117-4a02-8a06-1b35cf87aeba
-- title:
--   Auto: aux left Bump One Short Two raw scaled diagonal bound
-- statement:
--   The Auto construction uses the aux left Bump One Short Two raw scaled diagonal bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7579-L7630
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7579-L7630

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

theorem Auto.aux_leftBumpOneShortTwo_raw_scaled_diagonal_bound
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => Real.rpow 2 ((k : ℝ) / 2) *
          integralFctKernel
            (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤
      16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter := by sorry
