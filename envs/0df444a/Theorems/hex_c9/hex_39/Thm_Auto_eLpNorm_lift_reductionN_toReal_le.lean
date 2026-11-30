-- Prove2me | Theorems.hex_c9.hex_39.Thm_Auto_eLpNorm_lift_reductionN_toReal_le
-- name    : Auto.eLpNorm_lift_reductionN_toReal_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:00.227125+00:00
-- url     : https://prove2.me/theorems/c9398beb-0aed-41b8-907d-871a47536fc1
-- title:
--   Auto: e Lp Norm lift reduction N to Real le
-- statement:
--   The Auto construction uses the e Lp Norm lift reduction N to Real le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L547-L562
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L547-L562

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

theorem Auto.eLpNorm_lift_reductionN_toReal_le {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    (eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h j)) 1 volume).toReal ≤
      C_nReduction := by sorry
