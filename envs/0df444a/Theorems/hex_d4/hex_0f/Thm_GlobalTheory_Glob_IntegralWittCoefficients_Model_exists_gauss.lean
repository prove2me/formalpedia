-- Prove2me | Theorems.hex_d4.hex_0f.Thm_GlobalTheory_Glob_IntegralWittCoefficients_Model_exists_gauss
-- name    : GlobalTheory.Glob.IntegralWittCoefficients.Model.exists_gauss
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:55.821671+00:00
-- url     : https://prove2.me/theorems/d40fefd4-896a-5833-bc63-8bb260e746df
-- title:
--   Model: exists gauss
-- statement:
--   The Model construction uses the exists gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L32-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L32-L71

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_0a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyLiftObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.Glob.IntegralWittCoefficients.Model
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.Glob.IntegralWittCoefficients.Model.exists_gauss : ∃ (Λ : AddSubgroup ℂ) (c : ℂ), c ≠ 0 ∧
    (∀ z, z ∈ Λ ↔ ∃ m n : ℤ, (m : ℂ) + n * Complex.I = c * z) ∧ g2 Λ = 4 ∧ g3 Λ = 0 := by sorry
