-- Prove2me | Theorems.hex_ca.hex_0e.Thm_Renaud2019_Parisian_Bridges_killedGeneratorZeroMatchingSlope
-- name    : Renaud2019.Parisian.Bridges.killedGeneratorZeroMatchingSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:10.53115+00:00
-- url     : https://prove2.me/theorems/ca0e6a51-436b-562f-8953-34db4d0e8628
-- title:
--   Matched-slope generator at the reserve origin
-- statement:
--   The negative exponential branch fixes the origin jump term. The Gaussian term records only the difference in right curvature.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.killedGeneratorZeroMatchingSlope {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (p q θ k : ℝ)
    (hψ : L.ψ θ = p + q)
    (hneg : ∀ y ≤ 0, f y = k*Real.exp (θ*y))
    (hright : HasDerivWithinAt f (θ*k) (Ici 0) 0) :
    killedGenerator L p q f 0 = p*k + L.σ^2/2*(boundarySecond f 0 - θ^2*k) := by sorry
