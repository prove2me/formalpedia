-- Prove2me | Theorems.hex_78.hex_e7.Thm_Auto_fourierReal_standardBumpRescale_sub_integrable
-- name    : Auto.fourierReal_standardBumpRescale_sub_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:15.970258+00:00
-- url     : https://prove2.me/theorems/78e7a645-af74-4527-a9b0-86d19f17473e
-- title:
--   Auto: fourier Real standard Bump Rescale sub integrable
-- statement:
--   The Auto construction uses the fourier Real standard Bump Rescale sub integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L126-L140
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L126-L140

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

theorem Auto.fourierReal_standardBumpRescale_sub_integrable
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun u => aux_fourierReal
      (fun x => standardBumpRescale s x - standardBumpRescale t x) u) := by sorry
