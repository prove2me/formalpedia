-- Prove2me | Theorems.hex_5d.hex_53.Thm_GlobalTheory_Published_WeylIntegrationFormula_integral_mul_eq_zero
-- name    : GlobalTheory.Published.WeylIntegrationFormula.integral_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:21.825602+00:00
-- url     : https://prove2.me/theorems/5d539625-d07c-5957-9fe7-b15b8c45674a
-- title:
--   Weyl Integration Formula: integral mul eq zero
-- statement:
--   The Weyl Integration Formula construction uses the integral mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L394-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L394-L415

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

theorem GlobalTheory.Published.WeylIntegrationFormula.integral_mul_eq_zero (h : WeylIntegrationFormula) {n : ℕ} {ε : Fin n → Bool}
    (μ : Measure (UJ ε)) [μ.IsHaarMeasure] {f Θ : UJ ε → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hΘ : LocallyIntegrable Θ μ) (hcl : ∀ s x, IsRegSS (ujMat ε s) → Θ (x⁻¹ * s * x) = Θ s)
    (h0 : ∀ s, IsRegSS (ujMat ε s) → Θ s = 0 ∨
      ∀ (ds : Measure (cent s)) [ds.IsHaarMeasure] [ds.IsMulRightInvariant], HasOrbInt μ s ds f 0) :
    ∫ g, f g * Θ g ∂μ = 0 := by sorry
