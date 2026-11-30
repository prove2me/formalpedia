-- Prove2me | Theorems.hex_b2.hex_70.Thm_GlobalTheory_Ker_ScalarProduct_integral_polar
-- name    : GlobalTheory.Ker.ScalarProduct.integral_polar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:58:49.971123+00:00
-- url     : https://prove2.me/theorems/b27065e4-b297-5ed5-b0f3-856ca050c178
-- title:
--   Scalar Product: integral polar
-- statement:
--   The Scalar Product construction uses the integral polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaFunctionFundamentalDomainInnerProductBasic.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaFunctionFundamentalDomainInnerProductBasic.lean#L59-L77

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ScalarProduct
open GlobalTheory.HeisOrtho
variable {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]

theorem GlobalTheory.Ker.ScalarProduct.integral_polar {f g : X → ℂ} (hf : BM f) (hg : BM g) :
    ∫ w, f w * conj (g w) ∂ν =
      (1 / 4 : ℂ) * (((∫ w, ‖(f + (1 : ℂ) • g) w‖ ^ 2 ∂ν : ℝ) : ℂ) - ((∫ w, ‖(f + (-1 : ℂ) • g) w‖ ^ 2 ∂ν : ℝ) : ℂ) +
        I * ((∫ w, ‖(f + I • g) w‖ ^ 2 ∂ν : ℝ) : ℂ) - I * ((∫ w, ‖(f + (-I) • g) w‖ ^ 2 ∂ν : ℝ) : ℂ)) := by sorry
