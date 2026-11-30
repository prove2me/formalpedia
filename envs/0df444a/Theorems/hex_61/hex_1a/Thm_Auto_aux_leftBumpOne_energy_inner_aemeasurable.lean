-- Prove2me | Theorems.hex_61.hex_1a.Thm_Auto_aux_leftBumpOne_energy_inner_aemeasurable
-- name    : Auto.aux_leftBumpOne_energy_inner_aemeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:36.817143+00:00
-- url     : https://prove2.me/theorems/611a04b1-8358-5e79-9667-9b2b24be8e53
-- title:
--   Auto: aux left Bump One energy inner aemeasurable
-- statement:
--   The Auto construction uses the aux left Bump One energy inner aemeasurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9913-L9942
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9913-L9942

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

theorem Auto.aux_leftBumpOne_energy_inner_aemeasurable {n : ℕ}
    (psi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (k : ℤ) :
    AEMeasurable (fun x ↦
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) volume := by sorry
