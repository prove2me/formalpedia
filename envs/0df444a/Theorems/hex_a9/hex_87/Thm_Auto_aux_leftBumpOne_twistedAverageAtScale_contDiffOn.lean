-- Prove2me | Theorems.hex_a9.hex_87.Thm_Auto_aux_leftBumpOne_twistedAverageAtScale_contDiffOn
-- name    : Auto.aux_leftBumpOne_twistedAverageAtScale_contDiffOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:21.087486+00:00
-- url     : https://prove2.me/theorems/a98756af-4147-5d67-bbf3-e57b6a8377c2
-- title:
--   Auto: aux left Bump One twisted Average At Scale cont Diff On
-- statement:
--   The Auto construction uses the aux left Bump One twisted Average At Scale cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9495-L9543
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9495-L9543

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

theorem Auto.aux_leftBumpOne_twistedAverageAtScale_contDiffOn {n : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ContDiffOn ℝ 1
      (fun t ↦ twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f i y) x)
      (Set.Icc α β) := by sorry
