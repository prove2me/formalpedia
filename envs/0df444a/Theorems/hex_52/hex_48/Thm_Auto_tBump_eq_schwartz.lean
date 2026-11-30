-- Prove2me | Theorems.hex_52.hex_48.Thm_Auto_tBump_eq_schwartz
-- name    : Auto.tBump_eq_schwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:20:07.338646+00:00
-- url     : https://prove2.me/theorems/52483203-f261-5ef1-a8b1-5670332ed176
-- title:
--   Auto: t Bump eq schwartz
-- statement:
--   The Auto construction uses the t Bump eq schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1195-L1207
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1195-L1207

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

theorem Auto.tBump_eq_schwartz (phi : SchwartzMap ℝ ℝ) :
    ∃ tau : SchwartzMap ℝ ℝ, (tau : ℝ → ℝ) = aux_tBump phi := by sorry
