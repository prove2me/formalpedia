-- Prove2me | Theorems.hex_62.hex_ed.Thm_Auto_aux_diagonalBand_prefix_tendsto
-- name    : Auto.aux_diagonalBand_prefix_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:12.059759+00:00
-- url     : https://prove2.me/theorems/62ed0c8f-2584-5635-9a00-2023a3319c6a
-- title:
--   Auto: aux diagonal Band prefix tendsto
-- statement:
--   The Auto construction uses the aux diagonal Band prefix tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1534-L1594
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1534-L1594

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

theorem Auto.aux_diagonalBand_prefix_tendsto
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D)
    (J : {J : ℕ // 0 < J}) :
    Tendsto (fun H : ℕ => eLpNorm (fun y =>
      (∑ j ∈ Finset.range J.1,
        (∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h (j : ℤ) y)) -
        ∑ j ∈ Finset.range J.1, aux_liftPlaneKernel (D.kernel (j : ℤ)) y) 1 volume)
      atTop (nhds 0) := by sorry
