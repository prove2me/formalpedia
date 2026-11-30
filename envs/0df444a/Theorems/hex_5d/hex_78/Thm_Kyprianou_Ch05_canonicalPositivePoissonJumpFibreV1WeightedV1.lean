-- Prove2me | Theorems.hex_5d.hex_78.Thm_Kyprianou_Ch05_canonicalPositivePoissonJumpFibreV1WeightedV1
-- name    : Kyprianou.Ch05.canonicalPositivePoissonJumpFibreV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:55:44.715801+00:00
-- url     : https://prove2.me/theorems/5d78a2ca-f6f0-54c7-a25f-2654a69aba9c
-- title:
--   canonicalPositivePoissonJumpFibreV1WeightedV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalPositivePoissonJumpFibreV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) (hdrift : 0 ≤ d) :
    let X := fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, ∀ t : NNReal, 0 < t →
      X t w - Function.leftLim (fun s => X s w) t =
        (∫⁻ z in {(t : ℝ)} ×ˢ ({y : E | 0 < q y}), ENNReal.ofReal (q z.2)
          ∂(poissonRandomMeasure K Z w)).toReal := by sorry
