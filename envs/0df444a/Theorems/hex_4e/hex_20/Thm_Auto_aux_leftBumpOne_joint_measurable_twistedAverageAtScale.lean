-- Prove2me | Theorems.hex_4e.hex_20.Thm_Auto_aux_leftBumpOne_joint_measurable_twistedAverageAtScale
-- name    : Auto.aux_leftBumpOne_joint_measurable_twistedAverageAtScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:37.580654+00:00
-- url     : https://prove2.me/theorems/4e2030cc-ee41-5e34-8b6e-7c5064bcf6cd
-- title:
--   Auto: aux left Bump One joint measurable twisted Average At Scale
-- statement:
--   The Auto construction uses the aux left Bump One joint measurable twisted Average At Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9897-L9911
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9897-L9911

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

theorem Auto.aux_leftBumpOne_joint_measurable_twistedAverageAtScale {n : ℕ}
    (psi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (α : ℝ) :
    StronglyMeasurable (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
      twistedAverageAtScale (α * tx.1) (fun u ↦ psi u) (fun i y ↦ f i y) tx.2) := by sorry
