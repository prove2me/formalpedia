-- Prove2me | Theorems.hex_81.hex_27.Thm_GroundTheory_Automorphic_GodementSection_finIntegrand_restrictedTensor2
-- name    : GroundTheory.Automorphic.GodementSection.finIntegrand_restrictedTensor2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:20:47.485442+00:00
-- url     : https://prove2.me/theorems/8127459e-461b-53ca-b4fb-443d89c5468e
-- title:
--   Godement Section: fin Integrand restricted Tensor2
-- statement:
--   The Godement Section construction uses the fin Integrand restricted Tensor2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L591-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L591-L648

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

theorem GroundTheory.Automorphic.GodementSection.finIntegrand_restrictedTensor2 (χ₁ χ₂ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Ψ : ∀ v : S, (Fin 2 → v.1.adicCompletion K) → ℂ)
    {g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hg : ∀ v ∉ S, glAt v g ∈ GLnLocal.integralGL (v.adicCompletion K) 2) (s : ℂ)
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    restrictedTensor2 S Ψ (![0, (b : FiniteAdeleRing (𝓞 K) K)] ᵥ*
        (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))) *
        (finChar (χ₁ * χ₂⁻¹) b : ℂ) * ((finMod b : ℝ) : ℂ) ^ (2 * s) =
      (∏ v : S, GodementSectionLocal.slice (Ψ v) (glAt v.1 g)
          ((finiteComponent v.1 b : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K) *
        (((localChar χ₁ v.1 * (localChar χ₂ v.1)⁻¹) (finiteComponent v.1 b) : ℂˣ) : ℂ) *
        ((LocalField.modulus ((finiteComponent v.1 b : (v.1.adicCompletion K)ˣ) :
          v.1.adicCompletion K) : ℝ) : ℂ) ^ (2 * s)) *
        awayFactor (χ₁ * χ₂⁻¹) S (2 * s) b := by sorry
