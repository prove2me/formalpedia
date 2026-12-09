-- Prove2me | Theorems.hex_91.hex_34.Thm_Renaud2019_Parisian_Bridges_positiveScaleHarmonic
-- name    : Renaud2019.Parisian.Bridges.positiveScaleHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:19:07.725711+00:00
-- url     : https://prove2.me/theorems/91345eb5-88b1-5691-b98b-7d00e4c46e6b
-- title:
--   Positive Parisian scale is generator-harmonic
-- statement:
--   Express the scale as exponential minus weighted primitives and use their exact generator identities.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_71.hex_7c.Thm_Renaud2019_Parisian_Bridges_riskRootScaleDomain
import Theorems.hex_ae.hex_7f.Thm_Renaud2019_Parisian_Bridges_expWeightedScalePrimitive
import Theorems.hex_1d.hex_6e.Thm_Renaud2019_Parisian_Bridges_scalePrimitiveGeneratorOfDomain
import Theorems.hex_4e.hex_ed.Thm_Renaud2019_Parisian_Bridges_causalScaleConvolutionOfPrimitive
import Theorems.hex_13.hex_f2.Thm_Renaud2019_Parisian_Bridges_parisianScaleHarmonicOfPrimitive
import Theorems.hex_73.hex_23.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_nonnegative_discount
import Mathlib.Analysis.Calculus.Deriv.Mul
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

open Renaud2019.Parisian Renaud2019.Parisian.Bridges

theorem Renaud2019.Parisian.Bridges.positiveScaleHarmonic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hθ : 0 ≤ phi L (p+q)) (hψ : L.ψ (phi L (p+q)) = p+q)
    (hW1 : ContDiffOn ℝ 1 W (Ioi 0)) :
    let Z := parisianScale L p q W
    ∀ x > 0, L.GeneratorIntegrable Z x ∧ L.generator Z x = q*Z x := by sorry
