-- Prove2me | Theorems.hex_a3.hex_c8.Thm_Kyprianou_Ch05_positiveStripCumulativeCadlagV1WeightedV1
-- name    : Kyprianou.Ch05.positiveStripCumulativeCadlagV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:18.745491+00:00
-- url     : https://prove2.me/theorems/a3c8814f-c457-5e55-95d6-61c44f3db2b5
-- title:
--   Weighted mark-space extension: positiveStripCumulativeCadlagV1
-- statement:
--   Positive weighted Poisson integral on an arbitrary measurable mark space, generalising positiveStripCumulativeCadlagV1.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, canonical joint jump representation.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveStripCumulativeCadlagV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    (mu : Measure (ℝ × E))
    (hfin : ∀ t : NNReal, (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂mu) < ⊤) :
    let J := fun t : NNReal => (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂mu).toReal
    Monotone J ∧ IsCadlag J := by sorry
