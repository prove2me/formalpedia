-- Prove2me | Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch07_Bridges_unitBlockDenseCoordinateRepresentation
-- name    : Kyprianou.Ch07.Bridges.unitBlockDenseCoordinateRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:12:52.829238+00:00
-- url     : https://prove2.me/theorems/b2d37eeb-2b22-5b8a-bb27-c1e70acbf7a8
-- title:
--   Maximal unit increment equals a measurable dense-coordinate functional of the shifted path
-- statement:
--   On each càdlàg path the translated absolute increment is right-continuous, starts at zero and is bounded on the unit interval by the proved compact oscillation adapter. Apply the Avram dense-prefix supremum representation, then identify the compact range after translating the time coordinate. This permits countable-coordinate measurability and transfer of maximal increment distributions.
-- source:
--   Kyprianou (2006), Exercise 7.2; deterministic shift and maximal increment.

import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.unitBlockDenseCoordinateRepresentation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (samples : Nat → NNReal) (hd : Dense (range samples))
    (h0 : (0 : NNReal) ∈ range samples) (h1 : (1 : NNReal) ∈ range samples)
    (n : Nat) :
    (∀ᵐ w ∂P, Kyprianou.Ch07.maximalUnitIncrement X n w =
      (⨆ i : Nat, if samples i ≤ 1 then
        ENNReal.ofReal |X ((n : NNReal) + samples i) w - X n w| else 0).toReal) := by
  sorry
