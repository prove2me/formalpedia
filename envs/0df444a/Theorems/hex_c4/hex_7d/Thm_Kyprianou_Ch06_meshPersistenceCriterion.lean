-- Prove2me | Theorems.hex_c4.hex_7d.Thm_Kyprianou_Ch06_meshPersistenceCriterion
-- name    : Kyprianou.Ch06.meshPersistenceCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:44:05.125914+00:00
-- url     : https://prove2.me/theorems/c47d783d-fc06-52ed-9ff3-50d2048c6b22
-- title:
--   Uniform small mesh persistence bounds
-- statement:
--   Fixed-horizon geometric persistence bounds imply uniformly vanishing persistence when fixed-time persistence tends to zero, and a positive lower bound if the origin is irregular.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem meshPersistenceCriterion {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (B : Set Real)
    (T : NNReal → ENNReal)
    (hBounds : ∀ h d : NNReal, 0<h → 0<d →
      let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
      P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ T h ∧
      T h ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real)))) :
    ((∀ d : NNReal, 0<d →
      Tendsto (fun h : NNReal => P {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B})
        (𝓝[>] (0:NNReal)) (𝓝 0)) →
      ∀ e : Real, 0<e → ∃ δ : Real, 0<δ ∧
        ∀ h : Real, 0<h → h<δ → T h.toNNReal≤ENNReal.ofReal e) ∧
    (¬ IsRegularFor P X 0 B →
      ∃ c : ENNReal, 0<c ∧ c<⊤ ∧ ∃ δ : Real, 0<δ ∧
        ∀ h : Real, 0<h → h<δ → c≤T h.toNNReal) := by
  sorry
end Kyprianou.Ch06
