-- Prove2me | Theorems.hex_77.hex_f7.Thm_Kyprianou_Ch07_Bridges_independentProductSequencePairLaw
-- name    : Kyprianou.Ch07.Bridges.independentProductSequencePairLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:45:20.552538+00:00
-- url     : https://prove2.me/theorems/77f76eee-d3a6-561e-998f-ac921403d5dc
-- title:
--   Independent countable sequences have IID paired coordinates
-- statement:
--   Represent two independent countable sequences by two rows of an infinite product. Flatten the rows, transpose the product index and group by time. Each time coordinate is now an independent pair with product marginal law.
-- source:
--   Countable product measure transposition; Kesten signed-increment coupling.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.independentProductSequencePairLaw (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    let P := Measure.infinitePi (fun _ : Nat => F)
    let Q := Measure.infinitePi (fun _ : Nat => G)
    (P.prod Q).map (fun z : (Nat → Real) × (Nat → Real) => fun n : Nat => (z.1 n,z.2 n)) =
      Measure.infinitePi (fun _ : Nat => F.prod G) := by
  sorry
