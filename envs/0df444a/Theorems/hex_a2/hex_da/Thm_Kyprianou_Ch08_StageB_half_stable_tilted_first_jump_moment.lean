-- Prove2me | Theorems.hex_a2.hex_da.Thm_Kyprianou_Ch08_StageB_half_stable_tilted_first_jump_moment
-- name    : Kyprianou.Ch08.StageB.half_stable_tilted_first_jump_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:15:55.072952+00:00
-- url     : https://prove2.me/theorems/a2dab7ec-4819-526f-bfb1-de5d2dd72997
-- title:
--   Half-stable clock difference tilted first jump moment
-- statement:
--   For the bounded-variation Lévy exponent θ minus the square root of 2θ on nonnegative θ and physical drift one, the first negative jump moment tilted by two is one half.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_3d.hex_51.Thm_Kyprianou_Ch08_StageB_bv_tilted_negative_jump_first_moment_at_two
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Evaluate the first moment of the negative Lévy measure tilted by two
when the bounded-variation exponent is the half-stable difference exponent. -/

theorem Kyprianou.Ch08.StageB.half_stable_tilted_first_jump_moment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (A : SpectrallyNegativeLevy P F)
    (hBV : A.BoundedVariation) (hd : A.drift = 1)
    (hE : ∀ β : ℝ, 0 ≤ β → A.ψ β = β - Real.sqrt (2 * β)) :
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) ∂A.ν) =
      ENNReal.ofReal (1 / 2 : ℝ) := by sorry
