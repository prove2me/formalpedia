-- Prove2me | Theorems.hex_b9.hex_7e.Thm_UpperTheory_unfoldedIntegrand_measurable_integrable_of_re_gt_four
-- name    : UpperTheory.unfoldedIntegrand_measurable_integrable_of_re_gt_four
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:12:42.70494+00:00
-- url     : https://prove2.me/theorems/b97e1607-ca96-5d20-bf42-b9c747a568e6
-- title:
--   Upper Theory: unfolded Integrand measurable integrable of re gt four
-- statement:
--   The Upper Theory construction uses the unfolded Integrand measurable integrable of re gt four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/UnfoldedIntegrandMeasurableIntegrableOfReGtFour.lean#L11-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/UnfoldedIntegrandMeasurableIntegrableOfReGtFour.lean#L11-L76

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurableWhittakerIdeleDiagTorusMul
import Definitions.hex_31.hex_89.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerLintegralAbsPowBoundedOnMaximalCompact
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatRowLintegralAbsPowBounded
import Definitions.hex_43.hex_7d.Def_Development_AutomorphicArithmetic_WhittakerHecke_UnfoldedIntegrandMeasurableIntegrableOfReGtFour
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem UpperTheory.unfoldedIntegrand_measurable_integrable_of_re_gt_four :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (ω χ : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ), admitted D ω φ → Unit1 ω → (∀ a, (χ.1 a * ω.1 a) ^ 2 = 1) → ∀ (M₀ : Meas ℚ), ∀ Φ ∈ schwartzBruhatPi ℚ (Fin 2), ∀ s : ℂ, 4 < s.re →
        Measurable (Un.Hh D χ φ Φ s) ∧ Integrable (Un.Hh D χ φ Φ s) ((ideleMeasure ℚ).prod ((ideleMeasure ℚ).prod M₀.κ)) := by sorry
