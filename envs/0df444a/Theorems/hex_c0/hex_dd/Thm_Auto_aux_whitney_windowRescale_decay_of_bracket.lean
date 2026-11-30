-- Prove2me | Theorems.hex_c0.hex_dd.Thm_Auto_aux_whitney_windowRescale_decay_of_bracket
-- name    : Auto.aux_whitney_windowRescale_decay_of_bracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:33.156203+00:00
-- url     : https://prove2.me/theorems/c0dd0098-19a0-5c23-94da-fb70130d20e9
-- title:
--   Auto: aux whitney window Rescale decay of bracket
-- statement:
--   The Auto construction uses the aux whitney window Rescale decay of bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4690-L4704
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4690-L4704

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

theorem Auto.aux_whitney_windowRescale_decay_of_bracket
    (phi : SchwartzMap ℝ ℝ) (C : ℝ)
    (hphi : ∀ x : ℝ, |phi x| ≤ C * bracketBump x ^ 2)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |aux_windowRescale phi t x| ≤ C * scaledBracketBump 2 t x := by sorry
