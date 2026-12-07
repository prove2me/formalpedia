-- Prove2me | Theorems.hex_72.hex_91.Thm_UpperTheory_ConvolutionTheory_R2_Fo_capAbs
-- name    : UpperTheory.ConvolutionTheory.R2.Fo.capAbs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:39.411352+00:00
-- url     : https://prove2.me/theorems/729174dd-dd1b-50dc-8744-8aa3f350f5fb
-- title:
--   Fo: cap Abs
-- statement:
--   The Fo construction uses the cap Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/CapAbs.lean#L28-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/CapAbs.lean#L28-L88

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CapAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.Fo.capAbs :
    ∀ (V S T : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (V₀ : Submodule ℂ V) (S₀ : Submodule ℂ S) (Λ : V →ₗ[ℂ] S →ₗ[ℂ] T) (E : Fin 2 → Fin 2 → Module.End ℂ V) (P : Fin 2 → Fin 2 → Module.End ℂ T)
    (a : Fin 2 → Fin 2 → Module.End ℂ S) (e f h : Module.End ℂ S), Formalism.REAL.GlRel E → Formalism.REAL.GlRel P →
    (∀ i j, ∀ v ∈ V₀, E i j v ∈ V₀) → (∀ i j, ∀ s ∈ S₀, a i j s ∈ S₀) → (∀ s ∈ S₀, e s ∈ S₀) → (∀ s ∈ S₀, f s ∈ S₀) →
    (∀ i j, ∀ v ∈ V₀, ∀ s ∈ S₀, P i j (Λ v s) = Λ v (a i j s) + if i = j then Λ (E 1 1 v) s else 0) →
    (∀ v ∈ V₀, ∀ s ∈ S₀, Λ v (e s) = -Λ (E 0 1 v) s) → (∀ v ∈ V₀, ∀ s ∈ S₀, Λ v (f s) = -Λ (E 1 0 v) s) →
    e * f - f * e = h → a 0 0 + a 1 1 = -h →
    (a 0 0 - a 1 1) * (a 0 0 - a 1 1) + 2 * (a 0 1 * a 1 0 + a 1 0 * a 0 1) = h * h + 2 * (e * f + f * e) →
    ∀ u, ∀ v ∈ V₀, ∀ s ∈ S₀, Formalism.REAL.qdet P u (Λ v s) = Λ (Formalism.REAL.qdet E u v) s := by sorry
