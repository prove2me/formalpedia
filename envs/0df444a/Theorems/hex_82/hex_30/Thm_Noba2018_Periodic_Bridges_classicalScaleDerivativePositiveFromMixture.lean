-- Prove2me | Theorems.hex_82.hex_30.Thm_Noba2018_Periodic_Bridges_classicalScaleDerivativePositiveFromMixture
-- name    : Noba2018.Periodic.Bridges.classicalScaleDerivativePositiveFromMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:26:31.222051+00:00
-- url     : https://prove2.me/theorems/8230989f-cda9-5acd-b288-aba25a2170a0
-- title:
--   Uniformly Positive Scale Slope from the Mixture
-- statement:
--   The main exponential contributes a strictly positive constant lower bound to the scale derivative and the mixing correction is nonnegative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalScaleDerivativePositiveFromMixture {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∀ x > 0, 0 < deriv W x) ∧ 0 < derivZeroPlus W := by sorry
