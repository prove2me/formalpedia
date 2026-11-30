-- Prove2me | Theorems.hex_71.hex_7f.Thm_Auto_logarithmic_setIntegral_rescale
-- name    : Auto.logarithmic_setIntegral_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:12.869131+00:00
-- url     : https://prove2.me/theorems/717f54d6-36fa-59ea-8680-21aeb19b0cd3
-- title:
--   Auto: logarithmic set Integral rescale
-- statement:
--   The Auto construction uses the logarithmic set Integral rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1397-L1426
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1397-L1426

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

theorem Auto.logarithmic_setIntegral_rescale (a : ℝ) (ha : 0 < a)
    (g : ℝ → ℝ) :
    (∫ t : ℝ in Set.Icc a (a * 2), |g t| ^ 2 * t⁻¹) =
      ∫ t : ℝ in Set.Icc 1 2, |g (a * t)| ^ 2 * t⁻¹ := by sorry
