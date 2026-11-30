-- Prove2me | Theorems.hex_90.hex_a2.Thm_Auto_aux_mainTwisted_finset_four_family_square
-- name    : Auto.aux_mainTwisted_finset_four_family_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:09.293131+00:00
-- url     : https://prove2.me/theorems/90a27c9a-c08d-5b48-a883-7b38a24cc136
-- title:
--   Auto: aux main Twisted finset four family square
-- statement:
--   The Auto construction uses the aux main Twisted finset four family square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12091-L12102
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12091-L12102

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
open Filter Finset Topology

theorem Auto.aux_mainTwisted_finset_four_family_square {ι : Type*} (s : Finset ι)
    (a b c d : ι → ℝ≥0∞) :
    (∑ i ∈ s, (a i + b i + c i + d i) ^ 2) ≤
      4 * ((∑ i ∈ s, a i ^ 2) + (∑ i ∈ s, b i ^ 2) +
        (∑ i ∈ s, c i ^ 2) + (∑ i ∈ s, d i ^ 2)) := by sorry
