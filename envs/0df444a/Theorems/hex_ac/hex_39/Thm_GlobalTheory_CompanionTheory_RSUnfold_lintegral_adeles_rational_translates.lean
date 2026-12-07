-- Prove2me | Theorems.hex_ac.hex_39.Thm_GlobalTheory_CompanionTheory_RSUnfold_lintegral_adeles_rational_translates
-- name    : GlobalTheory.CompanionTheory.RSUnfold.lintegral_adeles_rational_translates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:52.048366+00:00
-- url     : https://prove2.me/theorems/ac39a86a-5f32-5e5c-9cdc-2cdf8155a00e
-- title:
--   RSUnfold: lintegral adeles rational translates
-- statement:
--   The RSUnfold construction uses the lintegral adeles rational translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L264-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L264-L275

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.lintegral_adeles_rational_translates (α : ℚˣ) (K : 𝔸[ℚ] → ℝ≥0∞) :
    ∫⁻ x, K x ∂adeleMeasure ℚ =
      ∑' b : ℚ, ∫⁻ x in fundamentalSet ℚ, K ((pri α : 𝔸[ℚ]) * (x + algebraMap ℚ 𝔸[ℚ] b)) ∂adeleMeasure ℚ := by sorry
