-- Prove2me | Theorems.hex_7c.hex_48.Thm_Kyprianou_Ch05_canonicalPositivePoissonNoFixedJumpV1WeightedV1
-- name    : Kyprianou.Ch05.canonicalPositivePoissonNoFixedJumpV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:25:04.067527+00:00
-- url     : https://prove2.me/theorems/7c482d1b-8baf-5dfc-8221-88d066d47d96
-- title:
--   Weighted canonical Poisson paths have no fixed-time jumps
-- statement:
--   The canonical positive-weight Poisson path almost surely equals its left limit at any deterministic strictly positive time.
-- source:
--   Kyprianou (2006), Ch. 5, marked Poisson compensation.

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Complex Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalPositivePoissonNoFixedJumpV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Λ : Type} [MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) (hdrift : 0 ≤ d) (t : NNReal) (ht : 0 < t) :
    let X := fun (s : NNReal) (w : Λ) =>
      d * (s : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (s : ℝ) ×ˢ {y : E | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, Function.leftLim (fun s => X s w) t = X t w := by sorry
