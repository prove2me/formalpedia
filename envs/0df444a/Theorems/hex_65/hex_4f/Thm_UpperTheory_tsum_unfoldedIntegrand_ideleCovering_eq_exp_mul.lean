-- Prove2me | Theorems.hex_65.hex_4f.Thm_UpperTheory_tsum_unfoldedIntegrand_ideleCovering_eq_exp_mul
-- name    : UpperTheory.tsum_unfoldedIntegrand_ideleCovering_eq_exp_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:12:40.692691+00:00
-- url     : https://prove2.me/theorems/654fc07b-a67c-525b-bb2c-ead582035ae7
-- title:
--   Upper Theory: tsum unfolded Integrand idele Covering eq exp mul
-- statement:
--   The Upper Theory construction uses the tsum unfolded Integrand idele Covering eq exp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/TsumUnfoldedIntegrandIdeleCoveringEqExpMul.lean#L85-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/TsumUnfoldedIntegrandIdeleCoveringEqExpMul.lean#L85-L171

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_95.hex_a8.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerScalarMulEqCentralCharSqMul
import Definitions.hex_39.hex_6c.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumWhittakerDiagTorusRatEqUnipotentConstantTe
import Definitions.hex_40.hex_af.Def_Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
import Definitions.hex_9d.hex_81.Def_Development_AutomorphicArithmetic_WhittakerHecke_TsumUnfoldedIntegrandIdeleCoveringEqExpMul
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
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.tsum_unfoldedIntegrand_ideleCovering_eq_exp_mul :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (ω χ : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ), admitted D ω φ → (∀ a, (χ.1 a * ω.1 a) ^ 2 = 1) → ∀ (Φ : (Fin 2 → A ℚ) → ℂ) (s : ℂ) (t : ℝ) (u : IdeleGroup ℚ), u ∈ UU →
        ∀ p : IdeleGroup ℚ × G1 ℚ, (Summable fun α : ℚˣ => Un.Hh D χ φ Φ s (Un.cov t u α * (p.1 * p.1)⁻¹, p)) →
        Complex.exp (2 * s * t) * (((χ.1 u : ℂˣ) : ℂ) * Un.Tt φ Φ t u p) = ∑' α : ℚˣ, Un.Hh D χ φ Φ s (Un.cov t u α * (p.1 * p.1)⁻¹, p) := by sorry
