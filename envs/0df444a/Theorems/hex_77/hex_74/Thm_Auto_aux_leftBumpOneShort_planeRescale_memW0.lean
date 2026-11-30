-- Prove2me | Theorems.hex_77.hex_74.Thm_Auto_aux_leftBumpOneShort_planeRescale_memW0
-- name    : Auto.aux_leftBumpOneShort_planeRescale_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:49.447891+00:00
-- url     : https://prove2.me/theorems/7774fb49-7668-5a59-9d71-770e1ea00fb8
-- title:
--   Auto: aux left Bump One Short plane Rescale mem W0
-- statement:
--   The Auto construction uses the aux left Bump One Short plane Rescale mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6643-L6654
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6643-L6654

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

theorem Auto.aux_leftBumpOneShort_planeRescale_memW0
    (Psi : RealPlane → ℝ) (hPsi : MemW0 Psi) {t : ℝ} (ht : 0 < t) :
    MemW0 (aux_planeRescale t Psi) := by sorry
