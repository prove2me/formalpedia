-- Prove2me | Theorems.hex_86.hex_f7.Thm_Kyprianou_ProofPreparation_poisson_bounded_count_probability_tendsto_zero
-- name    : Kyprianou.ProofPreparation.poisson_bounded_count_probability_tendsto_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T22:30:50.4032+00:00
-- url     : https://prove2.me/theorems/86f79ead-3fd8-4c00-9652-8c3f55cad900
-- title:
--   Kyprianou.ProofPreparation.poisson_bounded_count_probability_tendsto_zero
-- statement:
--   Automatically extracted helper theorem Kyprianou.ProofPreparation.poisson_bounded_count_probability_tendsto_zero from oversized parent candidate 81a258adc97c4344f640c13016c61161d02554f5de4b4ab7ab8267bce3298d43.
-- source:
--   candidate-decomposition:2004a3aa-1f5c-4edd-8bf7-f67523bab94c:81a258adc97c4344f640c13016c61161d02554f5de4b4ab7ab8267bce3298d43

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Nat Topology
set_option autoImplicit false

namespace Kyprianou.ProofPreparation
theorem poisson_bounded_count_probability_tendsto_zero
    (rate : ℕ → ℝ≥0)
    (hrate : Tendsto (fun n => (rate n : ℝ)) atTop atTop)
    (k : ℕ) :
    Tendsto (fun n => (poissonMeasure (rate n)) (Set.Iic k))
      atTop (𝓝 0) := by sorry
end Kyprianou.ProofPreparation
