-- Prove2me | Theorems.hex_c0.hex_85.Thm_Kyprianou_ProofPreparation_finite_poisson_prefix_real_shift_tendstoInDistribution
-- name    : Kyprianou.ProofPreparation.finite_poisson_prefix_real_shift_tendstoInDistribution
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T22:30:44.320905+00:00
-- url     : https://prove2.me/theorems/c0857618-df51-404b-9030-ec6aae1990fe
-- title:
--   Kyprianou.ProofPreparation.finite_poisson_prefix_real_shift_tendstoInDistribution
-- statement:
--   Automatically extracted helper theorem Kyprianou.ProofPreparation.finite_poisson_prefix_real_shift_tendstoInDistribution from oversized parent candidate 81a258adc97c4344f640c13016c61161d02554f5de4b4ab7ab8267bce3298d43.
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
theorem finite_poisson_prefix_real_shift_tendstoInDistribution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (N : Nat -> Omega -> Nat)
    (hN : forall k, AEMeasurable (N k) P)
    (hfinite : ∀ᵐ w ∂P,
       (∑' k, ((N k w : Nat) : ENNReal)) < ⊤) :
    TendstoInDistribution
      (fun n (w : Omega) =>
        (((∑ k ∈ Finset.range (n + 1), N k w) : Nat) : Real))
      atTop (fun w : Omega =>
        ((∑' k, ((N k w : Nat) : ENNReal)) : ENNReal).toReal)
      (fun _ => P) P := by sorry
end Kyprianou.ProofPreparation
