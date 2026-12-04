-- Prove2me | Theorems.hex_b2.hex_48.Thm_GlobalTheory_Published_WeylIntegrationFormula_integral_mul
-- name    : GlobalTheory.Published.WeylIntegrationFormula.integral_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:11.234177+00:00
-- url     : https://prove2.me/theorems/b24876f9-24e0-5716-b3f1-80eb34a27e6b
-- title:
--   Weyl Integration Formula: integral mul
-- statement:
--   The Weyl Integration Formula construction uses the integral mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L318-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L318-L392

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HCChar

theorem GlobalTheory.Published.WeylIntegrationFormula.integral_mul (h : WeylIntegrationFormula) {n : ℕ} {ε : Fin n → Bool}
    (μ : Measure (UJ ε)) [μ.IsHaarMeasure] {𝒯 : Finset (Subgroup (UJ ε))} (h𝒯 : IsCartanSystem 𝒯)
    (dt : ∀ T : Subgroup (UJ ε), Measure T) (hdt : ∀ T ∈ 𝒯, (dt T).IsHaarMeasure) {f Θ : UJ ε → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hΘ : LocallyIntegrable Θ μ)
    (hcl : ∀ s x, IsRegSS (ujMat ε s) → Θ (x⁻¹ * s * x) = Θ s) :
    (∀ T ∈ 𝒯, Integrable (fun t : T => ‖weylDisc (ujMat ε t)‖ * Θ t * quotInt T (dt T) μ (conjFn t f)) (dt T)) ∧
      ∫ g, f g * Θ g ∂μ = ∑ T ∈ 𝒯, (weylOrder T : ℂ)⁻¹ *
        ∫ t : T, ‖weylDisc (ujMat ε t)‖ * Θ t * quotInt T (dt T) μ (conjFn t f) ∂dt T := by sorry
