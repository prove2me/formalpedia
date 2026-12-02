-- Prove2me | Theorems.hex_b8.hex_11.Thm_AvramDividend_Penalty2015_corollary5_9
-- name    : AvramDividend.Penalty2015.corollary5_9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:05:50.315593+00:00
-- url     : https://prove2.me/theorems/b811e9a7-0c28-5215-ac36-159088c093e1
-- title:
--   Corollary 5.9 (Exponential and polynomial Gerber–Shiu functions)
-- statement:
--   The exponential scale function is a Gerber–Shiu function for the translated exponential payoff for each nonnegative tilt in Definition 5.8 and for negative tilts when the corresponding large-jump exponential moment is finite, as in Section 13. The right tilt derivatives at zero give the functions for translated monomials, provided the corresponding large-jump moment is finite.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Corollary 5.9.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem corollary5_9 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (a : ℝ) :
    (∀ v : ℝ,
      (0 ≤ v ∨ IntegrableOn (fun z => Real.exp (v * z)) (Iic (-1 : ℝ)) L.ν) →
      IsGerberShiu L q a (fun x => Real.exp (v * (x - a))) (exponentialScale L q W v)) ∧
    (∀ k : ℕ, 1 ≤ k →
      IntegrableOn (fun z : ℝ => |z| ^ k) (Iio (-1 : ℝ)) L.ν →
        IsGerberShiu L q a (fun x => (x - a) ^ k) (polynomialScale L q W k)) := by
  sorry

end AvramDividend.Penalty2015
