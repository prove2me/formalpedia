-- Prove2me | Theorems.hex_94.hex_1b.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_Pr_right1
-- name    : GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.Pr_right1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:30.950114+00:00
-- url     : https://prove2.me/theorems/941b77e3-e8c9-58b3-8f1c-c383160bc98e
-- title:
--   Rankin Selberg Hecke Projection: Pr right1
-- statement:
--   The Rankin Selberg Hecke Projection construction uses the Pr right1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L137-L138

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
variable {φ : G2 → ℂ} {ω c : HeckeCharacter ℚ}
variable {μ : Measure G2} {𝓕 : Set G2}

theorem GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.Pr_right1 {κ : G2} (hκ : ∀ g, φ (g * κ) = φ g) (u u' : G2) : Pr μ 𝓕 φ c (u * κ) u' = Pr μ 𝓕 φ c u u' := by sorry
