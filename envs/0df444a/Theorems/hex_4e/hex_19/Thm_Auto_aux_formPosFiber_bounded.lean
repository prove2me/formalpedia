-- Prove2me | Theorems.hex_4e.hex_19.Thm_Auto_aux_formPosFiber_bounded
-- name    : Auto.aux_formPosFiber_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:12:50.051409+00:00
-- url     : https://prove2.me/theorems/4e1968c7-a479-5d1f-8243-3aa4861e9463
-- title:
--   Auto: aux form Pos Fiber bounded
-- statement:
--   The Auto construction uses the aux form Pos Fiber bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L733-L789
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L733-L789

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_formPosFiber_bounded (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) :
    Auto.aux_bounded (aux_formPosFiber d F x) := by sorry
