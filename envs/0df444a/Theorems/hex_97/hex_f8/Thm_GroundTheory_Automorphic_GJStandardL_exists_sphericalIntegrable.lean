-- Prove2me | Theorems.hex_97.hex_f8.Thm_GroundTheory_Automorphic_GJStandardL_exists_sphericalIntegrable
-- name    : GroundTheory.Automorphic.GJStandardL.exists_sphericalIntegrable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:27.822197+00:00
-- url     : https://prove2.me/theorems/97f8464f-4038-571c-b732-4b6f2e170ae9
-- title:
--   GJStandard L: exists spherical Integrable
-- statement:
--   The GJStandard L construction uses the exists spherical Integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEngine.lean#L35-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEngine.lean#L35-L141

import Mathlib
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.exists_sphericalIntegrable (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    {f : AdelicGLn.AdelicGL K n → ℂ} (hfc : Continuous f)
    (hP : ∀ Ψ ∈ GJMatrix.matrixSchwartzBruhat K n, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      Integrable (GJGlobal.zetaIntegrand Ψ f s) ν)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (hξ : ∀ v, ξ v ∈ smoothVectors (π v))
    (hsph : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (integralGL (v.adicCompletion K) n) ∧ ℓ v (ξ v) = 1)
    (fi : AdelicGLn.InfiniteAdelicGL K n → ℂ)
    (hf : ∀ g, f g = fi (archComp K n g) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)
        (localComp n v g))
    (hf0 : ∃ g, f g ≠ 0) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      (∀ v ∉ S, Integrable (fun g : GL (Fin n) (v.adicCompletion K) ↦
        integralIndicator (v.adicCompletion K) n (g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) *
          Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g *
            detPow g (s + ((n : ℂ) - 1) / 2)) (localHaar n v)) ∧
      Multipliable fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
        zetaIntegral (localHaar n (v : HeightOneSpectrum (𝓞 K)))
          (integralIndicator ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) n)
          (Parabolic.matrixCoeff (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (π v) (ξ v) (ℓ v)) s := by sorry
