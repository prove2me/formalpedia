-- Prove2me | Theorems.hex_5a.hex_9e.Thm_UpperTheory_eigenspace_inf_spherical_le_closed_invariant
-- name    : UpperTheory.eigenspace_inf_spherical_le_closed_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:05:06.74754+00:00
-- url     : https://prove2.me/theorems/5a9e577f-d2b9-575a-8b18-b691e0b30cbb
-- title:
--   Upper Theory: eigenspace inf spherical le closed invariant
-- statement:
--   The Upper Theory construction uses the eigenspace inf spherical le closed invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigenspaceInfSphericalLeClosedInvariant.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigenspaceInfSphericalLeClosedInvariant.lean#L9-L50

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CompatEx
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_9f.hex_df.Def_Development_AutomorphicArithmetic_TwistedTraces_EigenspaceInfSphericalLeClosedInvariant
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C

theorem UpperTheory.eigenspace_inf_spherical_le_closed_invariant :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
        (V : Submodule ℂ (LL μ)) (a : TI K n) (x : ℝ) (P : Finset (Pl K)), IsSummand μ V →
        eigIn V (Oinf μ ν a) x ⊓ sphOff μ P ≤ V ∧
        IsClosed ((eigIn V (Oinf μ ν a) x ⊓ sphOff μ P : Submodule ℂ (LL μ)) : Set (LL μ)) ∧
        ∀ w ∈ P, ∀ (g : Gw n w), ∀ u ∈ eigIn V (Oinf μ ν a) x ⊓ sphOff μ P, rhoL μ w g u ∈ eigIn V (Oinf μ ν a) x ⊓ sphOff μ P := by sorry
