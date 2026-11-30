-- Prove2me | Theorems.hex_65.hex_a6.Thm_Auto_aux_whitney_tensorSquare_decay
-- name    : Auto.aux_whitney_tensorSquare_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:40.514205+00:00
-- url     : https://prove2.me/theorems/65a62b4d-5c5e-57d7-9a5c-5ac875ca4c9a
-- title:
--   Auto: aux whitney tensor Square decay
-- statement:
--   The Auto construction uses the aux whitney tensor Square decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4755-L4791
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4755-L4791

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

theorem Auto.aux_whitney_tensorSquare_decay
    (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t)
    (hdecay : ∀ x : ℝ, |f x| ≤ C * scaledBracketBump 2 t x)
    (v : RealPlane) :
    |tensorSquare f v| ≤ C ^ 2 *
      (scaledBracketBumpReal (3 / 2 : ℝ) t v.1 *
        scaledBracketBumpReal (3 / 2 : ℝ) t v.2) := by sorry
