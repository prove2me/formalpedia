-- Prove2me | Theorems.hex_71.hex_08.Thm_Renaud2019_Parisian_Bridges_profileOriginJet
-- name    : Renaud2019.Parisian.Bridges.profileOriginJet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:02.46765+00:00
-- url     : https://prove2.me/theorems/71082de3-ee2f-59d4-bed0-ffcbd651bf82
-- title:
--   Right first and second derivatives of the barrier profile
-- statement:
--   Use the glued first derivative, with the affine branch at a zero barrier and the scale branch when the barrier is positive.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.profileOriginJet {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hgb : 0 < parisianDeriv L p q W b)
    (hD : ∀ y ≥ 0, derivWithin (barrierProfile L p q W b) (Ici 0) y =
      if y ≤ b then parisianDeriv L p q W y/parisianDeriv L p q W b else 1)
    (hf : DifferentiableWithinAt ℝ (barrierProfile L p q W b) (Ici 0) 0) :
    let f := barrierProfile L p q W b
    let g := parisianDeriv L p q W
    HasDerivWithinAt f (g 0/g b) (Ici 0) 0 ∧
    ∀ d : ℝ, HasDerivWithinAt g d (Ici 0) 0 →
      boundarySecond f 0 = if b = 0 then 0 else d/g b := by sorry
