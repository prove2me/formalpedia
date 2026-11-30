-- Prove2me | Theorems.hex_be.hex_65.Thm_Kyprianou_Ch06_levyUniformMeshIIDIncrements
-- name    : Kyprianou.Ch06.levyUniformMeshIIDIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:33:40.425268+00:00
-- url     : https://prove2.me/theorems/be65d534-95c2-5644-adb9-b32edc4e26f8
-- title:
--   Uniform mesh Levy walk iid increments
-- statement:
--   Uniform sampling gives the independent stationary increment rectangle identity.
-- source:
--   Kyprianou (2006), Exercises 6.8–6.9

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem levyUniformMeshIIDIncrements {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (h : NNReal) (hh : 0<h) :
    let S (n : Nat) := X ((n:NNReal)*h)
    (∀ n, Measurable (S n)) ∧ (∀ᵐ w ∂P, S 0 w=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i} =
          ∏ i : Fin k, P {w | S 1 w∈A i}) := by
  sorry
end Kyprianou.Ch06
