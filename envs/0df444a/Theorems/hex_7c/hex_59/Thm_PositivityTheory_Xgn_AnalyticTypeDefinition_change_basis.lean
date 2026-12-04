-- Prove2me | Theorems.hex_7c.hex_59.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_change_basis
-- name    : PositivityTheory.Xgn.AnalyticTypeDefinition.change_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:37.293521+00:00
-- url     : https://prove2.me/theorems/7c597fb5-4524-590c-932d-252789e35cb0
-- title:
--   Analytic Type Definition: change basis
-- statement:
--   The Analytic Type Definition construction uses the change basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AnalyticTypeDefinition.lean#L65-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AnalyticTypeDefinition.lean#L65-L96

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_01.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOne
import Definitions.hex_85.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Definitions.hex_d5.hex_45.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AnalyticTypeDefinition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped TensorProduct
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AnalyticTypeDefinition

theorem PositivityTheory.Xgn.AnalyticTypeDefinition.change_basis {p q g : ℕ} (T T' : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (V : Fin p → Fin g → ℂ)
    (W : Fin q → Fin g → ℂ) (πe πf : Fin p ⊕ Fin q → Fin g → ℂ)
    (Se Sf A A' : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (hA : A.det = 1) (hA' : A'.det = 1)
    (h1 : ∀ m, T (πf m) = ∑ n, A m n • T (πe n)) (h2 : ∀ m, T' (πf m) = ∑ n, A' m n • T' (πe n))
    (hS : Sf = A * Se * A'ᵀ) (C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ) (Fm B : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ)
    (hC : ∀ a, T (∑ m, C a m • πf m) = V a) (hB : ∀ n, T' (πf n) = ∑ j, B j n • W j)
    (hF : ∀ j n, ∑ m, Fm j m * Sf m n = B j n) :
    ∃ (C' : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ) (Fm' B' : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ),
      (∀ a, T (∑ m, C' a m • πe m) = V a) ∧ (∀ n, T' (πe n) = ∑ j, B' j n • W j) ∧
      (∀ j n, ∑ m, Fm' j m * Se m n = B' j n) ∧ (Matrix.fromRows C' Fm').det = (Matrix.fromRows C Fm).det := by sorry
