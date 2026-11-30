-- Prove2me | Theorems.hex_a2.hex_3c.Thm_Kyprianou_ProofPreparation_poisson_prefix_rate_diverges
-- name    : Kyprianou.ProofPreparation.poisson_prefix_rate_diverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T22:30:43.55277+00:00
-- url     : https://prove2.me/theorems/a23ca3f0-6f94-47aa-a01e-603f1118f82f
-- title:
--   Kyprianou.ProofPreparation.poisson_prefix_rate_diverges
-- statement:
--   Automatically extracted helper theorem Kyprianou.ProofPreparation.poisson_prefix_rate_diverges from oversized parent candidate 81a258adc97c4344f640c13016c61161d02554f5de4b4ab7ab8267bce3298d43.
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
theorem poisson_prefix_rate_diverges
    (rate : ℕ → ℝ≥0)
    (hdiv : (∑' k, (rate k : ENNReal)) = ⊤) :
    Tendsto (fun n => ((∑ k ∈ Finset.range n, rate k) : ℝ))
      atTop atTop := by sorry
end Kyprianou.ProofPreparation
