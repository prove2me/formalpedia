-- Prove2me | Theorems.hex_9a.hex_ea.Thm_UpperTheory_zeta_integral_eq_lseries_mul_gamma_mul_eval_of_mem_level
-- name    : UpperTheory.zeta_integral_eq_lseries_mul_gamma_mul_eval_of_mem_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:55:10.605506+00:00
-- url     : https://prove2.me/theorems/9aeae90e-c409-52af-b005-736f00cde67e
-- title:
--   Upper Theory: zeta integral eq lseries mul gamma mul eval of mem level
-- statement:
--   The Upper Theory construction uses the zeta integral eq lseries mul gamma mul eval of mem level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel.lean#L48-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel.lean#L48-L140

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_RatIdeleAbsRealIdeleNatIdeleUnitIdeles
import Definitions.hex_64.hex_b9.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeIntegralEqIdeleIntegral
import Definitions.hex_d6.hex_90.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsIdeleCorrectingLowerRightEntry
import Definitions.hex_5b.hex_ad.Def_Development_AutomorphicArithmetic_WhittakerHecke_BottomRowCongruenceIffIdeleCongruence
import Definitions.hex_73.hex_37.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCongruenceConditionMulCongruenceUnitIff
import Definitions.hex_0d.hex_73.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralEvenPowerGaussianMulAbsRpow
import Definitions.hex_d0.hex_8d.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeInvPowTwoMulEqLSeries
import Definitions.hex_a6.hex_ca.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCongruenceArchIdeleMulFiniteNatIdele
import Definitions.hex_00.hex_fe.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsArchIdeleNatIdeleCongruenceUnitFactorizati
import Definitions.hex_86.hex_49.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_cd.hex_53.Thm_PI_EagonNorthcottZ_KK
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
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.zeta_integral_eq_lseries_mul_gamma_mul_eval_of_mem_level :
    ∀ (N : ℕ), 0 < N → ∀ (e : ℕ) (p : MvPolynomial (Fin 2) ℂ), p.IsHomogeneous (2 * e) → ∀ s : ℂ, 4 < s.re → ∀ k ∈ KK ℚ, k ∈ SS N →
        ∀ t : ℝ, re (k 1 0) = Real.sin t → re (k 1 1) = Real.cos t →
        Zr N p s k = (cT N : ℂ) * LSeries (sqN N) s * ((Real.pi : ℂ) ^ (-(s + e)) * Complex.Gamma (s + e)) *
          MvPolynomial.eval ![(Real.sin t : ℂ), (Real.cos t : ℂ)] p := by sorry
