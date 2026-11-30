-- Prove2me | Theorems.hex_84.hex_b8.Thm_Auto_aux_oneScaleWindowSequence_mem
-- name    : Auto.aux_oneScaleWindowSequence_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:44.05626+00:00
-- url     : https://prove2.me/theorems/84b8d672-4816-54ef-af73-465f778645df
-- title:
--   Auto: aux one Scale Window Sequence mem
-- statement:
--   The Auto construction uses the aux one Scale Window Sequence mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3141-L3152
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3141-L3152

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

theorem Auto.aux_oneScaleWindowSequence_mem
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 : SchwartzMap ℝ ℝ) :
    MemKernelSequence 1 (aux_oneScaleWindowSequence phi0 a) := by sorry
