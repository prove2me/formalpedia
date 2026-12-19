-- Prove2me | Theorems.hex_49.hex_74.Thm_UpperTheory_maximalCompact_integral_unipotent_norm_finite
-- name    : UpperTheory.maximalCompact_integral_unipotent_norm_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:11:42.543477+00:00
-- url     : https://prove2.me/theorems/4974d3a1-8ad6-55b6-a1b8-e7659b8f9887
-- title:
--   Upper Theory: maximal Compact integral unipotent norm finite
-- statement:
--   The Upper Theory construction uses the maximal Compact integral unipotent norm finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MaximalCompactIntegralUnipotentNormFinite.lean#L22-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MaximalCompactIntegralUnipotentNormFinite.lean#L22-L84

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_e8.hex_df.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurePreservingIdeleScaleAndConjOnMaximalCompa
import Definitions.hex_40.hex_af.Def_Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatRowLintegralAbsPowBounded
import Definitions.hex_3f.hex_d1.Def_Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactIntegralUnipotentNormFinite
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

theorem UpperTheory.maximalCompact_integral_unipotent_norm_finite :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (ω : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ), admitted D ω φ → ∀ (M₀ : Meas ℚ), ∀ Φ ∈ schwartzBruhatPi ℚ (Fin 2), ∀ (t : ℝ) (u : IdeleGroup ℚ), u ∈ UU →
        (_root_.UpperTheory.ConvolutionTheory.R2.M.J0 M₀ fun g => ∫⁻ b in fundamentalSet ℚ, ‖Un.Uu φ Φ t u (nU b * g)‖ₑ ∂(adeleMeasure ℚ)) ≠ ⊤ := by sorry
