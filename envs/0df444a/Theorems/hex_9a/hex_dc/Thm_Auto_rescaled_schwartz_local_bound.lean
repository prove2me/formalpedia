-- Prove2me | Theorems.hex_9a.hex_dc.Thm_Auto_rescaled_schwartz_local_bound
-- name    : Auto.rescaled_schwartz_local_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:08.615352+00:00
-- url     : https://prove2.me/theorems/9adcbbbe-59d5-5ca1-bafd-8a54ae3af275
-- title:
--   Auto: rescaled schwartz local bound
-- statement:
--   The Auto construction uses the rescaled schwartz local bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1224-L1280
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1224-L1280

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

theorem Auto.rescaled_schwartz_local_bound (tau : SchwartzMap ℝ ℝ)
    (a r s : ℝ) (ha : 0 < a) (hr : r ∈ Set.Ioo (a / 2) (3 * a / 2)) :
    |-(r⁻¹ ^ 2) * tau (r⁻¹ * s)| ≤
      ((2 / a) ^ 2 *
        (SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
          (1 + (3 * a / 2) ^ 2)) * (1 + s ^ 2)⁻¹ := by sorry
