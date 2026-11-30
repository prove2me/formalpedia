-- Prove2me | Theorems.hex_6e.hex_62.Thm_GroundTheory_Automorphic_GodementSection_integral_indicator_mul_awayFactor
-- name    : GroundTheory.Automorphic.GodementSection.integral_indicator_mul_awayFactor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:33.558219+00:00
-- url     : https://prove2.me/theorems/6e62c484-9d30-5175-ac0d-b99b80d2b983
-- title:
--   Godement Section: integral indicator mul away Factor
-- statement:
--   The Godement Section construction uses the integral indicator mul away Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L484-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L484-L536

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.integral_indicator_mul_awayFactor (μ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ v, v.asIdeal ∣ μ.conductor → v ∈ S) {z : ℂ}
    (hz : 1 < z.re) :
    Integrable (fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
      (if ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
        then (1 : ℂ) else 0) * awayFactor μ S z b) (finiteIdeleMeasure K) ∧
    ∫ b, (if ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
        then (1 : ℂ) else 0) * awayFactor μ S z b ∂finiteIdeleMeasure K =
      partialLFunction μ S z := by sorry
