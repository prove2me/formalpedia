-- Prove2me | Theorems.hex_74.hex_eb.Thm_UpperTheory_trace_eigenspace_of_selfAdjoint_invariant_subspaces
-- name    : UpperTheory.trace_eigenspace_of_selfAdjoint_invariant_subspaces
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:15:07.617947+00:00
-- url     : https://prove2.me/theorems/74ebe824-b47b-5c0c-bc15-d5f0d3947c45
-- title:
--   Upper Theory: trace eigenspace of self Adjoint invariant subspaces
-- statement:
--   The Upper Theory construction uses the trace eigenspace of self Adjoint invariant subspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceEigenspaceOfSelfAdjointInvariantSubspaces.lean#L154-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceEigenspaceOfSelfAdjointInvariantSubspaces.lean#L154-L205

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceEigenspaceOfSelfAdjointInvariantSubspaces
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace

theorem UpperTheory.trace_eigenspace_of_selfAdjoint_invariant_subspaces :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Ty Fx V : Submodule ℂ H),
        IsClosed (Ty : Set H) → IsClosed (Fx : Set H) → IsClosed (V : Set H) → Ty ≤ Fx → ∀ Oa : H →L[ℂ] H,
        ContinuousLinearMap.adjoint Oa = Oa → (∀ v ∈ Ty, Oa v ∈ Ty) → (∀ v ∈ Fx, Oa v ∈ Fx) → (∀ v ∈ Ty, prj V v ∈ Ty) →
        ∀ (x : ℝ) (κ : ℂ) (U S Θ : H →L[ℂ] H), FiniteDimensional ℂ ↥(eigIn (V ⊓ Ty) Oa x) →
          Commute U (Oa ∘L prj Fx) → (∀ v, S v ∈ Ty) → (∀ v, U (S v) ∈ Ty) →
          trOn (eigIn V (Oa ∘L prj Fx) x) (U ∘L (κ • (Oa ∘L S)) ∘L Θ) = (κ * x) * trOn (eigIn (V ⊓ Ty) Oa x) (U ∘L S ∘L Θ) := by sorry
