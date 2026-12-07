-- Prove2me | Theorems.hex_94.hex_a8.Thm_GlobalTheory_CompanionTheory_RankinUnfold_fd_unfold
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.fd_unfold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:18.635948+00:00
-- url     : https://prove2.me/theorems/94a8dcfa-c07c-55d6-a62b-c15275bbee49
-- title:
--   Rankin Unfold: fd unfold
-- statement:
--   The Rankin Unfold construction uses the fd unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean#L66-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean#L66-L116

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinUnfold.fd_unfold {𝓓 : Set Jd} (hm : MeasurableSet 𝓓) (hu : ∀ a : Jd, ∃! α : ℚˣ, pri α * a ∈ 𝓓)
    (f : Jd → ℂ) (hf : Continuous f)
    (hfin : ∫⁻ a in 𝓓, ∑' α : ℚˣ, ‖f (pri α * a)‖ₑ ∂ideleMeasure ℚ < ∞) :
    ∫ a in 𝓓, ∑' α : ℚˣ, f (pri α * a) ∂ideleMeasure ℚ = ∫ a, f a ∂ideleMeasure ℚ := by sorry
