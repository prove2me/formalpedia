-- Prove2me | Theorems.hex_a1.hex_8e.Thm_Auto_aux_leftBumpOneShort_planeFourier_normalize_diagonal
-- name    : Auto.aux_leftBumpOneShort_planeFourier_normalize_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:26.906022+00:00
-- url     : https://prove2.me/theorems/a18eaa8f-eda8-4616-945f-771b33ed3c9b
-- title:
--   Auto: aux left Bump One Short plane Fourier normalize diagonal
-- statement:
--   The Auto construction uses the aux left Bump One Short plane Fourier normalize diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5753-L5775
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5753-L5775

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

theorem Auto.aux_leftBumpOneShort_planeFourier_normalize_diagonal
    (D : ℝ) (hD : 0 < D) (M : RealPlane → ℝ)
    (m : ℕ) (xi : ℝ)
    (hraw : ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier M (WithLp.toLp 2 ![z, -z])) xi‖ ≤ D) :
    ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier (fun v => D⁻¹ * M v)
        (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1 := by sorry
