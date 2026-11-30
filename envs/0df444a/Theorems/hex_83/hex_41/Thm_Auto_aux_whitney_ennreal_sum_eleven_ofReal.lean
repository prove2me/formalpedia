-- Prove2me | Theorems.hex_83.hex_41.Thm_Auto_aux_whitney_ennreal_sum_eleven_ofReal
-- name    : Auto.aux_whitney_ennreal_sum_eleven_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:28.391253+00:00
-- url     : https://prove2.me/theorems/83416f8d-5ae8-517b-9786-b5419d59bc44
-- title:
--   Auto: aux whitney ennreal sum eleven of Real
-- statement:
--   The Auto construction uses the aux whitney ennreal sum eleven of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5652-L5655
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5652-L5655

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

theorem Auto.aux_whitney_ennreal_sum_eleven_ofReal (C : ℝ) :
    (∑ _ : Fin 11, ENNReal.ofReal C) = ENNReal.ofReal (11 * C) := by sorry
