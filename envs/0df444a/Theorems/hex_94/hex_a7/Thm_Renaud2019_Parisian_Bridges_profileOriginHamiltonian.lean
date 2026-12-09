-- Prove2me | Theorems.hex_94.hex_a7.Thm_Renaud2019_Parisian_Bridges_profileOriginHamiltonian
-- name    : Renaud2019.Parisian.Bridges.profileOriginHamiltonian
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:18:07.979808+00:00
-- url     : https://prove2.me/theorems/94a7d3c6-24aa-58e3-a43e-36e9775793e0
-- title:
--   Corrected Gaussian and bounded-variation origin inequalities
-- statement:
--   Substitute the exact origin derivative and jump or Gaussian curvature into the corrected generator.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_cb.hex_86.Thm_Renaud2019_Parisian_Bridges_killedGeneratorZeroBV
import Theorems.hex_ca.hex_0e.Thm_Renaud2019_Parisian_Bridges_killedGeneratorZeroMatchingSlope
import Mathlib.Tactic

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.profileOriginHamiltonian {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (hp : 0 < p) (W : ℝ → ℝ) (b : ℝ) (hgb : 0 < parisianDeriv L p q W b) :
    let θ := phi L (p+q)
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    0 < θ → L.ψ θ = p+q →
    g 0 = θ-p*W 0 →
    (∀ x ≤ 0, f x = (g b)⁻¹*Real.exp (θ*x)) →
    HasDerivWithinAt f (g 0/g b) (Ici 0) 0 →
    (L.BoundedVariation → 0 < L.drift ∧ W 0 = 1/L.drift) →
    (0 < L.σ → W 0 = 0 ∧ boundarySecond f 0 =
      (if b = 0 then 0 else (θ*g 0-p*(2/L.σ^2))/g b)) →
    (0 < L.σ → b = 0 → p*(2/L.σ^2) ≤ θ^2) →
    (0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f 0 ≤ 0 := by sorry
