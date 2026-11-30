-- Prove2me | Theorems.hex_c1.hex_14.Thm_Auto_aux_phiJ_profile_eq_zero_of_one_lt_abs
-- name    : Auto.aux_phiJ_profile_eq_zero_of_one_lt_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:45:18.602075+00:00
-- url     : https://prove2.me/theorems/c114b6d0-5f5f-5c23-a09a-81b7e30bfdce
-- title:
--   Auto: aux phi J profile eq zero of one lt abs
-- statement:
--   The Auto construction uses the aux phi J profile eq zero of one lt abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1542-L1549
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1542-L1549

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

theorem Auto.aux_phiJ_profile_eq_zero_of_one_lt_abs (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) (x : ℝ) (hx : 1 < |x|) :
    aux_phiJ_profile phi x = 0 := by sorry
