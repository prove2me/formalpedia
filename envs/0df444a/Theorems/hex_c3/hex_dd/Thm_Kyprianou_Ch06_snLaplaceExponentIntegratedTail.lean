-- Prove2me | Theorems.hex_c3.hex_dd.Thm_Kyprianou_Ch06_snLaplaceExponentIntegratedTail
-- name    : Kyprianou.Ch06.snLaplaceExponentIntegratedTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:54:11.890869+00:00
-- url     : https://prove2.me/theorems/c3dd4085-70d3-5617-98f3-d7ead23fc5fc
-- title:
--   Spectrally negative Laplace exponent divided by its parameter
-- statement:
--   The positive Laplace exponent divided by its parameter equals the drift plus the Gaussian term, large negative jump first moment, and integrated tail kernel.
-- source:
--   Kyprianou (2006), Exercise 6.5; integrated Levy tail.

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
set_option autoImplicit false
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

namespace Kyprianou.Ch06
theorem snLaplaceExponentIntegratedTail
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) X.ν)
    (θ : ℝ) (hθ : 0 < θ) :
    IntegrableOn
      (fun t : ℝ => (1 - Real.exp (-θ * t)) * (X.ν (Iio (-t))).toReal)
      (Ioi (0 : ℝ)) ∧
    X.ψ θ / θ =
      X.c + X.σ ^ 2 * θ / 2 + (∫ y in Iic (-1 : ℝ), y ∂X.ν) +
      (∫ t in Ioi (0 : ℝ),
        (1 - Real.exp (-θ * t)) * (X.ν (Iio (-t))).toReal) := by
  sorry
end Kyprianou.Ch06
