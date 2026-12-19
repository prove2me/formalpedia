-- Prove2me | Theorems.hex_6a.hex_95.Thm_UpperTheory_whittakerFunction_continuous_bounded_equivariant
-- name    : UpperTheory.whittakerFunction_continuous_bounded_equivariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:11:45.582376+00:00
-- url     : https://prove2.me/theorems/6a952739-a970-5b66-b2e1-2ab239dada52
-- title:
--   Upper Theory: whittaker Function continuous bounded equivariant
-- statement:
--   The Upper Theory construction uses the whittaker Function continuous bounded equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerFunctionContinuousBoundedEquivariant.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerFunctionContinuousBoundedEquivariant.lean#L20-L44

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_1f.hex_3f.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerUnipotentMulEqAdditiveCharMul
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerPeriodAddSmulAndNormLe
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerFunctionContinuousBoundedEquivariant
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.whittakerFunction_continuous_bounded_equivariant :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (ω : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ), admitted D ω φ →
        Continuous (Wo D φ) ∧ (∃ B : ℝ, ∀ h, ‖Wo D φ h‖ ≤ B) ∧
        (∀ (u : Fin 2 → A ℚ) h, Wo D φ (nE D u * h) = ψ (-(u 1)) * Wo D φ h) ∧
        (∀ z h, Wo D φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z * h) = ((ω.1 (ideleNorm ℚ E z) : ℂˣ) : ℂ) * Wo D φ h) := by sorry
