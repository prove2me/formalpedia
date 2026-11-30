-- Prove2me | Theorems.hex_9b.hex_be.Thm_Auto_sum_eLpNorm_lift_reductionN_toReal_le
-- name    : Auto.sum_eLpNorm_lift_reductionN_toReal_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:04.857317+00:00
-- url     : https://prove2.me/theorems/9bbe19c2-5823-5c80-9aeb-016dabf6684a
-- title:
--   Auto: sum e Lp Norm lift reduction N to Real le
-- statement:
--   The Auto construction uses the sum e Lp Norm lift reduction N to Real le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L564-L575
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L564-L575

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

theorem Auto.sum_eLpNorm_lift_reductionN_toReal_le {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (J : ℕ) :
    (∑ l : Fin J,
      (eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h (l : ℤ))) 1 volume).toReal) ≤
        C_nReduction * J := by sorry
