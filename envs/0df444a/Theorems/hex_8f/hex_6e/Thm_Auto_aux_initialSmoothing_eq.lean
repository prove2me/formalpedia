-- Prove2me | Theorems.hex_8f.hex_6e.Thm_Auto_aux_initialSmoothing_eq
-- name    : Auto.aux_initialSmoothing_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:15.934133+00:00
-- url     : https://prove2.me/theorems/8f6e6174-ac87-5d8e-8153-90a41f82e3ab
-- title:
--   Auto: aux initial Smoothing eq
-- statement:
--   The Auto construction uses the aux initial Smoothing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1287-L1391
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1287-L1391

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

theorem Auto.aux_initialSmoothing_eq
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D) (j : ℤ) :
    aux_largeScaleSmoothing (D.kernel j) (D.a (j - 1)) = D.kernel j := by sorry
