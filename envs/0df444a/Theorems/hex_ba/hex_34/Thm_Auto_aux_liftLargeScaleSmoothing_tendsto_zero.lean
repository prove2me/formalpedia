-- Prove2me | Theorems.hex_ba.hex_34.Thm_Auto_aux_liftLargeScaleSmoothing_tendsto_zero
-- name    : Auto.aux_liftLargeScaleSmoothing_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:11.355866+00:00
-- url     : https://prove2.me/theorems/ba3424f0-1d38-55c4-af2d-c8fcb9faf657
-- title:
--   Auto: aux lift Large Scale Smoothing tendsto zero
-- statement:
--   The Auto construction uses the aux lift Large Scale Smoothing tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1516-L1532
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1516-L1532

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

theorem Auto.aux_liftLargeScaleSmoothing_tendsto_zero
    (D : ReductionData) (j : ℤ) :
    Tendsto (fun H : ℕ => eLpNorm
      (aux_liftPlaneKernel
        (aux_largeScaleSmoothing (D.kernel j) ((2 : ℝ) ^ H * D.a j))) 1 volume)
      atTop (nhds 0) := by sorry
