-- Prove2me | Theorems.hex_60.hex_18.Thm_Auto_aux_normASum_E1_integral_eq_real
-- name    : Auto.aux_normASum_E1_integral_eq_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:45:35.792827+00:00
-- url     : https://prove2.me/theorems/6018dc8f-d00b-56d7-b5be-ee21e6df0b49
-- title:
--   Auto: aux norm ASum E1 integral eq real
-- statement:
--   The Auto construction uses the aux norm ASum E1 integral eq real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L251-L254
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L251-L254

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

theorem Auto.aux_normASum_E1_integral_eq_real (g : ℝ → ℝ) :
    (∫ s : EuclideanSpace ℝ (Fin 1), g (s 0)) = ∫ t : ℝ, g t := by sorry
