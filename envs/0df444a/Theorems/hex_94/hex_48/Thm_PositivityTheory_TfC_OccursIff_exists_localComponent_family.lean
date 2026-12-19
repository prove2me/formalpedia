-- Prove2me | Theorems.hex_94.hex_48.Thm_PositivityTheory_TfC_OccursIff_exists_localComponent_family
-- name    : PositivityTheory.TfC.OccursIff.exists_localComponent_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:02:31.976053+00:00
-- url     : https://prove2.me/theorems/94486ddd-0aa1-589e-aa6f-4f4fddddcc0d
-- title:
--   Occurs Iff: exists local Component family
-- statement:
--   The Occurs Iff construction uses the exists local Component family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccursIff.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccursIff.lean#L38-L52

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
import Definitions.hex_8a.hex_bc.Def_Development_WeilBound_CuspidalAdmissibility_OccTrace
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.TfC.OccursIff.exists_localComponent_family (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n))
    [μ.IsHaarMeasure] (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)))
    (hle : V ≤ cuspidalL2 μ) (hcl : IsClosed (V : Set (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ))))
    (hinv : (rightRegularRep (rationalGLOne K n) μ).IsInvariant V) (hne : V ≠ ⊥)
    (hirr : ∀ V' ≤ V, IsClosed (V' : Set (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ))) →
      (rightRegularRep (rationalGLOne K n) μ).IsInvariant V' → V' = ⊥ ∨ V' = V)
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (π : Representation ℂ (GL (Fin n) (w.adicCompletion K)) W),
      GroundTheory.Automorphic.IsAdmissible π ∧ π.IsIrreducible ∧
      ∃ F : Set (W →ₗ[ℂ] Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)),
        (∀ f ∈ F, (∀ x, f x ∈ V) ∧ ∀ g x, f (π g x) =
          rightRegularRep (rationalGLOne K n) μ (MultiplicityOne.finProj K n (AdelicGLn.localEmbedding w g)) (f x)) ∧
        ∀ u ∈ V, u ≠ 0 → ∃ f ∈ F, ∃ x, inner ℂ (f x) u ≠ 0 := by sorry
