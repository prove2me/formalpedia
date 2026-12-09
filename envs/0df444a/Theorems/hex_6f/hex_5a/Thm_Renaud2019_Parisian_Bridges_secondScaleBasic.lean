-- Prove2me | Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
-- name    : Renaud2019.Parisian.Bridges.secondScaleBasic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:46:41.308943+00:00
-- url     : https://prove2.me/theorems/6f5a8ad1-6bfb-59e1-862f-5b5e2efd8253
-- title:
--   Exponential Parisian second scale identities
-- statement:
--   The Parisian root is positive and larger than the ordinary scale root. The second scale function equals the exponential on nonpositive reserves and its translated exponential integral on all reserves; its derivative on strictly positive reserves is the stated Parisian derivative.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_59.hex_40.Thm_Noba2018_Periodic_Bridges_tiltedScaleTail
import Theorems.hex_fb.hex_92.Thm_Noba2018_Periodic_Bridges_tiltedScaleDerivative
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.secondScaleBasic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ phi L q < θ ∧
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) ∧
    (∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) ∧
    (∀ x > 0, HasDerivAt Z (g x) x) := by sorry
