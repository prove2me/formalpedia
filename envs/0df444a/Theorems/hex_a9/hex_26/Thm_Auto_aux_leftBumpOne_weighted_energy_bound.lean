-- Prove2me | Theorems.hex_a9.hex_26.Thm_Auto_aux_leftBumpOne_weighted_energy_bound
-- name    : Auto.aux_leftBumpOne_weighted_energy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:42.938683+00:00
-- url     : https://prove2.me/theorems/a9266ce4-9a48-5843-9a79-385df7c7967e
-- title:
--   Auto: aux left Bump One weighted energy bound
-- statement:
--   The Auto construction uses the aux left Bump One weighted energy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10111-L10169
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10111-L10169

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOne_weighted_energy_bound
    (u v w C D P X Y : ℝ≥0∞)
    (hu0 : u ≠ 0) (hutop : u ≠ ∞) (hv0 : v ≠ 0) (hvtop : v ≠ ∞)
    (hweight : u⁻¹ ^ ((2 : ℝ)⁻¹) * v⁻¹ ^ ((2 : ℝ)⁻¹) = w)
    (hX : u * X ≤ 2 * C * P) (hY : v * Y ≤ 2 * D * P) :
    8 * X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹) ≤
      16 * w * C ^ ((2 : ℝ)⁻¹) * D ^ ((2 : ℝ)⁻¹) * P := by sorry
