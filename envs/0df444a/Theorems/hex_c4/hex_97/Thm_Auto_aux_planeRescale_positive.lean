-- Prove2me | Theorems.hex_c4.hex_97.Thm_Auto_aux_planeRescale_positive
-- name    : Auto.aux_planeRescale_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:19.213596+00:00
-- url     : https://prove2.me/theorems/c4975d05-42b6-585d-a960-7efdad0aa5f4
-- title:
--   Auto: aux plane Rescale positive
-- statement:
--   The Auto construction uses the aux plane Rescale positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3928-L3954
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3928-L3954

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

theorem Auto.aux_planeRescale_positive (Psi : RealPlane → ℝ)
    (hpos : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * Psi v)
    {t : ℝ} (ht : 0 < t) :
    ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * aux_planeRescale t Psi v := by sorry
