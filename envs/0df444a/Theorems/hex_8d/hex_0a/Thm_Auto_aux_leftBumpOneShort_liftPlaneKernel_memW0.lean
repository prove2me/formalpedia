-- Prove2me | Theorems.hex_8d.hex_0a.Thm_Auto_aux_leftBumpOneShort_liftPlaneKernel_memW0
-- name    : Auto.aux_leftBumpOneShort_liftPlaneKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:53.787705+00:00
-- url     : https://prove2.me/theorems/8d0a1d73-ee2b-5194-93aa-265b0e897c14
-- title:
--   Auto: aux left Bump One Short lift Plane Kernel mem W0
-- statement:
--   The Auto construction uses the aux left Bump One Short lift Plane Kernel mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6656-L6669
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6656-L6669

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

theorem Auto.aux_leftBumpOneShort_liftPlaneKernel_memW0
    (M : RealPlane → ℝ) (hM : MemW0 M) :
    MemW0 (aux_liftPlaneKernel M) := by sorry
