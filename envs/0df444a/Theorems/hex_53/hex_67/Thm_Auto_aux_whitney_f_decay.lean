-- Prove2me | Theorems.hex_53.hex_67.Thm_Auto_aux_whitney_f_decay
-- name    : Auto.aux_whitney_f_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:37.133233+00:00
-- url     : https://prove2.me/theorems/536735a4-164a-5201-8534-4e0844f8870d
-- title:
--   Auto: aux whitney f decay
-- statement:
--   The Auto construction uses the aux whitney f decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4706-L4753
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4706-L4753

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

theorem Auto.aux_whitney_f_decay
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * t) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * t) x| ≤
      (2 : ℝ) ^ 9 * C_uniPair * scaledBracketBump 2 t x := by sorry
