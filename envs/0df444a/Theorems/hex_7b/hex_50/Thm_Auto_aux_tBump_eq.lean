-- Prove2me | Theorems.hex_7b.hex_50.Thm_Auto_aux_tBump_eq
-- name    : Auto.aux_tBump_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:20:00.907132+00:00
-- url     : https://prove2.me/theorems/7b50c1a9-163e-49db-9f84-2b763e688e40
-- title:
--   Auto: aux t Bump eq
-- statement:
--   The Auto construction uses the aux t Bump eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1169-L1174
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1169-L1174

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

theorem Auto.aux_tBump_eq (phi : SchwartzMap ℝ ℝ) (u : ℝ) :
    aux_tBump phi u = phi u + u * deriv (fun z : ℝ ↦ phi z) u := by sorry
