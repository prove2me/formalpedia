-- Prove2me | Theorems.hex_d7.hex_d0.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_eq_zero_of_mul_eq_zero
-- name    : GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.eq_zero_of_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:57.960864+00:00
-- url     : https://prove2.me/theorems/d7d0676c-3833-5d3f-ba33-d4e74c79a958
-- title:
--   Rankin Selberg LFunction Analytic: eq zero of mul eq zero
-- statement:
--   The Rankin Selberg LFunction Analytic construction uses the eq zero of mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L18-L37

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic

theorem GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.eq_zero_of_mul_eq_zero {Lf T Dd : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ} (hs₀ : s₀ ∈ U)
    (hL : Differentiable ℂ Lf) {t : ℂ} (ht : Lf t ≠ 0) (hT : ContinuousOn T U) (hT0 : T s₀ ≠ 0)
    (hD : ContinuousOn Dd U) (h : ∀ s ∈ U, Lf s * T s * Dd s = 0) : Dd s₀ = 0 := by sorry
