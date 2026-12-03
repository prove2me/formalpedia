-- Prove2me | Theorems.hex_6a.hex_19.Thm_GroundTheory_Automorphic_GodementSection_finSection_restrictedTensor2
-- name    : GroundTheory.Automorphic.GodementSection.finSection_restrictedTensor2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:17.734298+00:00
-- url     : https://prove2.me/theorems/6a190157-9910-591a-8b0a-c6167f3b734d
-- title:
--   Godement Section: fin Section restricted Tensor2
-- statement:
--   The Godement Section construction uses the fin Section restricted Tensor2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L771-L816
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L771-L816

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

theorem GroundTheory.Automorphic.GodementSection.finSection_restrictedTensor2 (χ₁ χ₂ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {Ψ : ∀ v : S, (Fin 2 → v.1.adicCompletion K) → ℂ}
    (hΨ : ∀ v, Ψ v ∈ GodementSectionLocal.schwartzBruhat2 (v.1.adicCompletion K))
    (hχ₁ : ∀ v, v.asIdeal ∣ χ₁.conductor → v ∈ S) (hχ₂ : ∀ v, v.asIdeal ∣ χ₂.conductor → v ∈ S)
    {s : ℂ} (hs : 1 < 2 * s.re) {g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hg : ∀ v ∉ S, glAt v g ∈ GLnLocal.integralGL (v.adicCompletion K) 2) :
    finSection χ₁ χ₂ s (restrictedTensor2 S Ψ) g =
      (∏ v : S, GodementSectionLocal.localSection (localChar χ₁ v.1) (localChar χ₂ v.1) s (Ψ v)
        (glAt v.1 g)) * partialLFunction (χ₁ * χ₂⁻¹) S (2 * s) := by sorry
