-- Prove2me | Theorems.hex_d1.hex_7e.Thm_UpperTheory_V_Z_Inf_genFE
-- name    : UpperTheory.V.Z.Inf.genFE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:13.395972+00:00
-- url     : https://prove2.me/theorems/d17e7d9b-f5a7-5485-a1d5-7e39031cfe56
-- title:
--   Inf: gen FE
-- statement:
--   The Inf construction uses the gen FE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/GenericFunctionalEquation/GenFE.lean#L13-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/GenericFunctionalEquation/GenFE.lean#L13-L103

import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_73.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_GenericFunctionalEquation_GenFE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory NumberField.mixedEmbedding
open GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardL GroundTheory.Automorphic.GodementJacquet GroundTheory.Automorphic.GLnLocal
open scoped SchwartzMap Classical
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Inf
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem UpperTheory.V.Z.Inf.genFE (hn : 2 ≤ n) (μ : Measure (Reduction.normOneGL K n))
    [μ.IsHaarMeasure] {φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ} (h₁ : φ₁ ∈ AutomorphicForm.cuspForms K n)
    (h₂ : φ₂ ∈ AutomorphicForm.cuspForms K n)
    (hA : ∀ (t : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
      φ₁ (Reduction.centralSection K n t * x) = φ₁ x)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hRS : ramifiedPlaces K ⊆ S)
    {V : HeightOneSpectrum (𝓞 K) → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (hξ : ∀ v, ξ v ∈ smoothVectors (π v))
    (hℓs : ∀ v : HeightOneSpectrum (𝓞 K), ℓ v ∈ smoothVectors (Representation.dual (π v)))
    (hsph : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (integralGL (v.adicCompletion K) n) ∧ ℓ v (ξ v) = 1)
    (hℓK : ∀ v ∉ S, ℓ v ∈ fixedVectors (Representation.dual (π v)) (integralGL (v.adicCompletion K) n))
    (hirr : ∀ v, (π v).IsIrreducible) (hadm : ∀ v, IsAdmissible (π v))
    (z : HeightOneSpectrum (𝓞 K) → Fin n → ℂˣ)
    (hz : ∀ v ∉ S, Spherical.IsSatakeParameter (F := v.adicCompletion K) (π v) (localHaar n v) (z v))
    (fi : AdelicGLn.InfiniteAdelicGL K n → ℂ)
    (hf : ∀ g, GJGlobal.matrixCoeff μ φ₁ φ₂ g = fi (archComp K n g) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)
        (localComp n v g))
    (hf0 : ∃ g, GJGlobal.matrixCoeff μ φ₁ φ₂ g ≠ 0)
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v)) (hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) :
    ∃ c c' : ℂ, c ≠ 0 ∧ c' ≠ 0 ∧ (∀ v ∈ S, IsSchwartzBruhat
      (GJMatrix.localMatrixFourier (GroundTheory.Global.localAdelicChar K v) (Φ v))) ∧
      ∀ φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ), ∃ (σ : ℝ) (Λ : ℂ → ℂ), Differentiable ℂ Λ ∧ ∀ s : ℂ, σ < s.re →
        partialL S π s ≠ 0 ∧
        Λ s = c * archZeta Measure.haar φ fi s * (∏ v ∈ S, zetaIntegral (localHaar n v) (Φ v)
          (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s) * partialL S π s ∧
        Λ (1 - s) = c' * archZeta Measure.haar (archMatrixFourier φ) (fun x ↦ fi x⁻¹) s *
          (∏ v ∈ S, zetaIntegral (localHaar n v) (GJMatrix.localMatrixFourier (GroundTheory.Global.localAdelicChar K v) (Φ v))
            (fun g ↦ Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g⁻¹) s) * dualPartialL S π s := by sorry
