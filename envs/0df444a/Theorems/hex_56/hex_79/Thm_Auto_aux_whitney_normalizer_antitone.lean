-- Prove2me | Theorems.hex_56.hex_79.Thm_Auto_aux_whitney_normalizer_antitone
-- name    : Auto.aux_whitney_normalizer_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:07.284284+00:00
-- url     : https://prove2.me/theorems/5679c8e6-ebe2-5f1f-b8e8-7e88c9d43fab
-- title:
--   Auto: aux whitney normalizer antitone
-- statement:
--   The Auto construction uses the aux whitney normalizer antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5571-L5592
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5571-L5592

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

theorem Auto.aux_whitney_normalizer_antitone {n J K : ℕ} (hn : 2 ≤ n)
    (hK : 0 < K) (hKJ : K ≤ J) :
    min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) ≤
      min 1 (Real.rpow (K : ℝ)
        (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) := by sorry
